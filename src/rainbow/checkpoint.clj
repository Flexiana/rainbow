(ns rainbow.checkpoint
  "Kernel-replayable checkpoints of a checked environment: read, write, replay and cached load.

  `replay-checkpoint` re-checks every declaration with the kernel. `load-checkpoint` replays a file the
  first time it is loaded in a JVM; a successful replay is then cached by path and the SHA-256 of the file's
  bytes, so a later load of the same bytes returns the cached result without the kernel, and a store entry
  changed in between is not seen. Changed bytes are always replayed. Rejections are not cached.

  Replay refuses a declaration the kernel rejects and a checkpoint id or environment id that differs from
  the one recorded in the file. Those ids are not tamper evidence: anyone can recompute them, so an edit that
  rewrites them and keeps every declaration well typed replays, for example one that changes what a name
  refers to (CHANGELOG 1.4.4, A1). Such an edit shows only as an environment id or names id that differs from
  the one a claim cites. (Error categories keep their original :day54/... keywords.)"
  (:require [rainbow.checkpoint.store :as store]
            [clojure.edn :as edn]
            [clojure.java.io :as io]
            [rainbow.canonical :as canonical]
            [rainbow.environment :as environment]
            [rainbow.foreign.mathlib :as mathlib]
            [rainbow.persistence :as persistence])
  (:import (java.io PushbackReader ByteArrayInputStream ByteArrayOutputStream)
           (java.math BigInteger)
           (java.security MessageDigest)
           (java.util.zip GZIPInputStream GZIPOutputStream)))

(def checkpoint-path "artifacts/day54/checkpoint.edn.gz")

(defn replay-checkpoint
  "Checks a checkpoint value and rebuilds its environment through the kernel. value is an
  unpacked checkpoint map (as load-checkpoint reads it). Checks, in order: schema version 1, the
  recorded :rainbow.checkpoint/id against the recomputed content id, the pinned Mathlib version
  and commit, no duplicate remaining target, no remaining target that is also mapped; then
  replays the stored environment, re-checking every declaration.

  Returns {:status :replayed :checkpoint/id id :source ... :environment env :environment/id id
  :names/id id :mappings ... :remaining-targets ... :remaining-partitions ... :latest-outcomes
  ...} (plus :retracted-mappings when the value has them), or {:status :rejected :error/category
  c} with c named unsupported-schema, checkpoint-id-mismatch, version-mismatch, commit-mismatch,
  duplicate-targets, mapped-target-remains, or environment-rejected (with :cause, the
  environment replay result). The checkpoint id is a content hash anyone can recompute: an edit
  that keeps every declaration well typed but changes what a name refers to replays (CHANGELOG
  1.4.4, A1), so a claim by name should cite :names/id as well as :environment/id.

  Example:
    ;; value, a checkpoint map as written
    (checkpoint/replay-checkpoint value)
    ;; => {:status :replayed :checkpoint/id \"sha256:...\" :environment ... ...}"
  [value]
  (let [expected (canonical/content-id
                  (dissoc value :rainbow.checkpoint/id))
        names (mapv :foreign/name (:remaining-targets value))
        mapped (set (map :foreign/name (:mappings value)))]
    (cond
      (not= 1 (:rainbow.checkpoint/schema-version value))
      {:status :rejected :error/category :day54/unsupported-schema}

      (not= expected (:rainbow.checkpoint/id value))
      {:status :rejected :error/category :day54/checkpoint-id-mismatch}

      (not= mathlib/pinned-version (get-in value [:source :version]))
      {:status :rejected :error/category :day54/version-mismatch}

      (not= mathlib/pinned-commit (get-in value [:source :commit]))
      {:status :rejected :error/category :day54/commit-mismatch}

      (not= (count names) (count (set names)))
      {:status :rejected :error/category :day54/duplicate-targets}

      (some mapped names)
      {:status :rejected :error/category :day54/mapped-target-remains}

      :else
      (let [replay (persistence/replay-artifact (:environment value))]
        (if (= :replayed (:status replay))
          (cond-> {:status :replayed
                   :checkpoint/id expected
                   :source (:source value)
                   :environment (:environment replay)
                   :environment/id (:environment-id replay)
                   :names/id (:names-id replay)
                   :mappings (:mappings value)
                   :remaining-targets (:remaining-targets value)
                   :remaining-partitions (:remaining-partitions value)
                   :latest-outcomes (:latest-outcomes value)}
            ;; mappings withdrawn by a migration (1.4.2): kept visible, carried into every later checkpoint
            (:retracted-mappings value) (assoc :retracted-mappings (:retracted-mappings value)))
          {:status :rejected :error/category :day54/environment-rejected
           :cause replay})))))

(defn- read-bytes [path]
  (with-open [input (io/input-stream path)
              output (ByteArrayOutputStream.)]
    (io/copy input output)
    (.toByteArray output)))

(defn- content-key [path content]
  [(str path) (format "%064x" (BigInteger. 1 (.digest (MessageDigest/getInstance "SHA-256")
                                                     ^bytes content)))])

(defn- read-value
  ([path] (read-value path (read-bytes path)))
  ([path content]
   (with-open [raw (ByteArrayInputStream. content)
               input (if (.endsWith (str path) ".gz") (GZIPInputStream. raw) raw)
               reader (PushbackReader. (io/reader input))]
     (store/expand (edn/read {:eof nil} reader)))))

(defn- write-value! [path value]
  (let [file (io/file (str path))
        serialized (binding [*print-namespace-maps* false
                             *print-length* nil *print-level* nil
                             *print-meta* false *print-dup* false *print-readably* true]
                     (str (pr-str value) "\n"))]
    (when-let [parent (.getParentFile file)] (.mkdirs parent))
    (if (.endsWith (str path) ".gz")
      (with-open [output (GZIPOutputStream. (io/output-stream file))
                  writer (io/writer output)]
        (.write writer serialized))
      (spit file serialized))))

(def ^:private replay-cache (atom {}))

(def checkpoint-migrations-paths
  "Records of releases that rewrote stored checkpoints, each mapping a checkpoint id to the id it was
  rewritten to."
  ["artifacts/migrations/1.4.2-checkpoint-ids.edn" "artifacts/migrations/1.4.3-checkpoint-ids.edn"])

(def ^:private migrated-checkpoint-ids
  (delay (into {} (map #(:migration/checkpoint-ids (edn/read-string (slurp %)))) checkpoint-migrations-paths)))

(defn same-input-checkpoint?
  "Whether a precommitted input checkpoint id names the checkpoint with id `actual`: it is that id, or a
  recorded checkpoint migration rewrote the precommitted checkpoint, possibly in several steps, into it.
  A precommitment is never edited after the fact; the migration record says what happened to its input.

  Both arguments are checkpoint id strings; the migration records are the files named in
  checkpoint-migrations-paths, read on first use. Returns true or false; a nil precommitted id
  is false, and a migration is never followed backwards.

  Example:
    ;; a checkpoint rewritten in 1.4.2 and rebuilt from source in 1.4.3
    (checkpoint/same-input-checkpoint?
      \"sha256:62a17c10b9119f7ace0d2f06e2b79a0236b59b3a5a8d531516f696313eb483ad\"
      \"sha256:913020e32023c621869090c17fcdc7b562870fb00f889206c15062ab7d79cbd1\")
    ;; => true"
  [precommitted actual]
  (loop [id precommitted seen #{}]
    (cond (= id actual) true
          (or (nil? id) (seen id)) false
          :else (recur (get @migrated-checkpoint-ids id) (conj seen id)))))

(defn load-checkpoint
  "Reads the checkpoint at path (gzip-compressed EDN when the name ends in .gz, plain EDN
  otherwise) and replays it with replay-checkpoint. Returns replay-checkpoint's result: {:status
  :replayed :environment env :environment/id id :names/id id ...} or {:status :rejected
  :error/category ...}; a file that cannot be read or parsed gives {:status :rejected
  :error/category c :message text} with c named checkpoint-read-failed.

  Within one JVM a successful replay is cached by path and SHA-256 of the file bytes. Each load
  reads the bytes afresh; a cache miss parses that same snapshot, including gzip decoding.
  Changed content is replayed even when timestamps are preserved; rejections are not cached. Loading checks what
  replay-checkpoint checks, no more: an edit that changes what names refer to and keeps every
  declaration well typed replays (CHANGELOG 1.4.4, A1).

  Example:
    (checkpoint/load-checkpoint \"artifacts/day54/checkpoint.edn.gz\")
    ;; expected => {:status :replayed :checkpoint/id \"sha256:...\" :environment ... ...}"
  [path]
  (try
    (let [content (read-bytes path)
          key (content-key path content)]
      (or (get @replay-cache key)
          (let [result (replay-checkpoint (read-value path content))]
            ;; A rejection can be transient (I/O or a smaller reduction budget).
            ;; Only completed successful replays are reusable.
            (when (= :replayed (:status result))
              (swap! replay-cache assoc key result))
            result)))
    (catch Throwable throwable
      {:status :rejected
       :error/category :day54/checkpoint-read-failed
       :message (.getMessage throwable)})))

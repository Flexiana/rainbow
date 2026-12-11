(ns rainbow.view.lp
  "`lein lp-view <instance.edn> <certificate.edn> [out-dir]`: run the LP optimality certificate
  checker (rainbow.or.lp-certificate/certify) and write the LP Certificate Viewer: index.html with
  its data inline, and lp-view.json.

  The instance is what certify reads, {:matrix :capacities :margins} with optional :sense
  (:maximize, :minimize) and :equalities [{:row :value}]; the certificate is {:plan :prices} with
  :equality-prices when there are equalities. Numbers are exact rationals. Optional text for the
  page (:title :story :source :objective-label, :variables [{:name :label}], :constraints
  [\"..\"]) may sit in the instance file; it is shown as given and never checked. Any other key, in
  either file, is refused naming the nearest known key (B-20261104-1).

  Untrusted. The verdict is certify's: the kernel checks one instance of
  optimization/signed-lp-optimality-certificate-on. The page also shows each comparison that proof
  is built from, every number of them confirmed by its own kernel check, so a refused certificate
  names the comparison that failed. Negative controls (the same checks with a number off by one)
  must be refused, or nothing is written."
  (:require [clojure.java.io :as io]
            [clojure.string :as string]
            [rainbow.checkpoint :as checkpoint]
            [rainbow.edn-text :as edn-text]
            [rainbow.elaborate :as elaborate]
            [rainbow.kernel :as kernel]
            [rainbow.math.logic.function :as f]
            [rainbow.math.rational.signed.decide-order :as decide-order]
            [rainbow.math.rational.signed.lp-duality-on :as lp-on]
            [rainbow.or.lp-certificate :as lp]
            [rainbow.view :as view]))

(def default-checkpoint "artifacts/ahof/d63-eligibility-traces/checkpoint.edn.gz")

(defn environment
  "The checkpoint (replayed by the kernel) with the LP duality and signed-order modules.

  path names a checkpoint (default default-checkpoint, relative to the Rainbow directory).
  Returns the environment certify and steps check against; throws an ex-info \"checkpoint did not
  replay: <path>\" carrying :result (the replay result without its environment) when the
  checkpoint is missing or does not replay.

  Example:
    (:status (lp/certify (lp-view/environment)
                         {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]}))
    ;; => :certified"
  ([] (environment default-checkpoint))
  ([path] (let [r (checkpoint/load-checkpoint path)]
            (when-not (= :replayed (:status r)) (throw (ex-info (str "checkpoint did not replay: " path) {:result (dissoc r :environment)})))
            (-> (:environment r) lp-on/extend-environment decide-order/extend-environment))))

(defn- q [v] (str (rationalize v)))
(defn- dot [a b] (reduce +' 0 (map *' (map rationalize a) (map rationalize b))))
(def ^:private szero (f/const* 'signed/zero []))
(defn- call [name & args] (apply f/app (f/const* name []) args))

(defn- kcheck
  "Elaborate and kernel-check value : type; {:kernel :checked} or {:kernel :rejected :category ..}."
  [env value type]
  (let [v (elaborate/core-expression env value) t (elaborate/core-expression env type)]
    (if (and (= :elaborated (:status v)) (= :elaborated (:status t)))
      (let [r (kernel/check env (:term v) (:term t))]
        (cond-> {:kernel (:status r)} (not= :checked (:status r)) (assoc :category (get-in r [:error :error/category]))))
      {:kernel :rejected :category :elaboration-failed})))

(defn- confirm
  "The kernel confirms that term equals the exact rational value."
  [env term value]
  (let [l (#'lp/signed-literal value)]
    (assoc (kcheck env (#'lp/computed-equivalence term l) (#'lp/seq-equiv term l)) :value (q value))))

(defn- decide [env a b] (kcheck env (#'lp/decided-at-most a b) (#'lp/sle a b)))

(defn steps
  "Every comparison of the certificate, each decided by the kernel on its own, for an instance in
  standard form (maximize, <= rows), plus the negative controls.

  instance is the LP merged with its certificate, {:matrix :capacities :margins :plan :prices},
  every field a vector. Returns {:rows [..] :columns [..] :primal-objective :dual-objective
  :objectives-equal :gap :controls}: one map per row and per column, each comparison a kernel
  verdict {:kernel :checked} or {:kernel :rejected :category ..} (with :value, the rational as
  text, for an equality to a number); :gap is dual minus primal objective as text; :controls are
  the same checks with a number off by one, which must come back :rejected.

  Example:
    (lp-view/steps env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]})
    ;; => {:rows [{:index 0 ...} {:index 1 ...}] :columns [{:index 0 ...} {:index 1 ...}] :gap \"0\" ...}"
  [env {:keys [matrix capacities margins plan prices] :as instance}]
  (let [{:keys [x y b c row-activity dual-price objective dual-objective]} (#'lp/instance-terms instance)
        sadd #(call 'signed/add %1 %2) sneg #(call 'signed/negate %)
        primal (dot margins plan) dual (dot capacities prices)]
    {:rows (vec (for [i (range (count capacities)) :let [act (dot (matrix i) plan) at (f/app (row-activity x) [:nat i])
                                                         bt (f/app b [:nat i]) slack (-' (rationalize (capacities i)) act)]]
                  {:index i :activity (confirm env at act) :capacity (q (capacities i))
                   :within-capacity (decide env at bt) :slack (confirm env (sadd bt (sneg at)) slack)
                   :price (q (prices i)) :price-nonnegative (decide env szero (f/app y [:nat i]))
                   :binding (zero? slack) :complementary (q (*' slack (rationalize (prices i))))}))
     :columns (vec (for [j (range (count margins)) :let [price (dot (map #(nth % j) matrix) prices) pt (f/app dual-price [:nat j])
                                                         ct (f/app c [:nat j]) reduced (-' price (rationalize (margins j)))]]
                     {:index j :plan (q (plan j)) :margin (q (margins j))
                      :plan-nonnegative (decide env szero (f/app x [:nat j]))
                      :column-price (confirm env pt price) :covers-margin (decide env ct pt)
                      :reduced-cost (confirm env (sadd pt (sneg ct)) reduced) :complementary (q (*' reduced (rationalize (plan j))))}))
     :primal-objective (confirm env (objective x) primal)
     :dual-objective (confirm env dual-objective dual)
     :objectives-equal (kcheck env (#'lp/computed-equivalence dual-objective (objective x)) (#'lp/seq-equiv dual-objective (objective x)))
     :gap (q (-' dual primal))
     :controls {:objective-off-by-one (confirm env (objective x) (inc' primal))
                :activity-off-by-one (confirm env (f/app (row-activity x) [:nat 0]) (inc' (dot (matrix 0) plan)))
                :capacity-exceeded (decide env (#'lp/signed-literal (inc' (rationalize (capacities 0)))) (f/app b [:nat 0]))}}))

(defn- as-vectors
  "The data with every vector a Clojure vector, so that the steps can index it (EDN may hold a
  list). A vector is returned as itself, so the data certify sees, and its audit id, are unchanged."
  [data]
  (cond-> (reduce (fn [d k] (if (sequential? (get d k)) (update d k vec) d))
                  data [:capacities :margins :plan :prices :equality-prices])
    (sequential? (:matrix data)) (update :matrix #(mapv vec %))
    (sequential? (:equalities data)) (update :equalities #(mapv (fn [e] (update e :row vec)) %))))

(def page-keys
  "The instance file's optional page text, shown as given and never checked."
  #{:title :story :source :objective-label :variables :constraints})

(def ^:private variable-keys #{:name :label})

(defn unknown-key-problem
  "nil, or the refusal for the first key lp-view does not read (B-20261104-1: such a key was dropped
  without a word, so `:sence :minimize` certified the plan for maximize and `:equality` for
  :equalities dropped the equality row): in the instance file, anything but the LP's keys and the
  page text; in the certificate file, anything but :plan :prices :equality-prices; in an entry of
  :variables, anything but :name :label. The message names the key and, when it looks like a
  misspelling (B-20261108-1), the nearest known one; any other key is \"not a key lp-view reads\",
  a key that is not a keyword is answered that keys are keywords, and a key that belongs in the
  other file says so. (An unknown key inside an equality is refused by
  shape-problem, which checked-data calls next.)

  instance and certificate are the two files' EDN maps. The refusal is {:status :rejected
  :error/category :lp-certificate/unknown-key :key :nearest :message}.

  Example:
    (lp-view/unknown-key-problem {:sence :minimize :matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}
                                 {:plan [3 0] :prices [0 2]})
    ;; => {:status :rejected :error/category :lp-certificate/unknown-key :key :sence :nearest :sense
    ;;     :message \"unknown instance key :sence; did you mean :sense?\"}"
  [instance certificate]
  (let [instance-known (into lp/instance-keys page-keys)
        problem (fn [what m known other other-file]
                  (when-let [{:keys [key nearest message]} (lp/unknown-key m known what nil "lp-view")]
                    {:status :rejected :error/category :lp-certificate/unknown-key :key key :nearest nearest
                     :message (if (contains? other key)
                                (str "unknown " what " " (pr-str key) "; " (pr-str key) " belongs in the " other-file " file")
                                message)}))]
    (or (problem "instance key" instance instance-known lp/certificate-keys "certificate")
        (problem "certificate key" certificate lp/certificate-keys instance-known "instance")
        (when (sequential? (:variables instance))
          (some (fn [[j v]]
                  (when-let [{:keys [key nearest message]} (and (map? v) (lp/unknown-key v variable-keys "key" (str ":variables entry " j) "lp-view"))]
                    {:status :rejected :error/category :lp-certificate/unknown-key :key key :nearest nearest :message message}))
                (map-indexed vector (:variables instance)))))))

(defn checked-data
  "What certify is given: the instance's LP fields with the certificate's. Throws, naming the field,
  when the shape is wrong (rainbow.or.lp-certificate/shape-problem): a plan or price vector of the
  wrong length or an entry that is not an exact rational is refused before anything is checked or
  written, never shown as certified. A key lp-view does not read is refused the same way, naming it
  and, for a misspelling, the nearest known key (unknown-key-problem, B-20261104-1, B-20261108-1).

  Returns the merged map {:matrix :capacities :margins :plan :prices}, with :sense :equalities
  :equality-prices when given, every vector a Clojure vector; the page text is left out. The
  thrown ex-info carries the refusal's data and :lp-view/refused :unknown-key or :shape.

  Example:
    (lp-view/checked-data {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :title \"E06\"}
                          {:plan [3 0] :prices [0 2]})
    ;; => {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]}"
  [instance certificate]
  (when-let [problem (unknown-key-problem instance certificate)]
    (throw (ex-info (:message problem) (assoc (dissoc problem :status) :lp-view/refused :unknown-key))))
  (let [checked (merge (select-keys instance [:matrix :capacities :margins :sense :equalities])
                       (select-keys certificate [:plan :prices :equality-prices]))]
    (when-let [problem (lp/shape-problem checked)]
      (throw (ex-info (:message problem) (assoc (dissoc problem :status) :lp-view/refused :shape))))
    (as-vectors checked)))

(defn page-variables
  "The page's text for the n columns: one {:name :label} of strings per column. The instance file's
  :variables are taken in order (a missing :name is x<j>, a missing :label is empty); a column they
  do not describe is x<j> with an empty label. The page lists only the labels that are not empty,
  so an instance without labels shows no legend.

  given is the instance's :variables (nil or anything not sequential reads as none); n is the
  number of columns. Returns a vector of n maps; x<j> counts from 1.

  Example:
    (lp-view/page-variables [{:name \"chairs\"}] 2)
    ;; => [{:name \"chairs\" :label \"\"} {:name \"x2\" :label \"\"}]"
  [given n]
  (let [given (if (sequential? given) (vec given) [])]
    (vec (for [j (range n) :let [v (get given j)]]
           {:name (str (or (when (map? v) (:name v)) (str "x" (inc j))))
            :label (str (or (when (map? v) (:label v)) ""))}))))

(defn page-constraints
  "The page's text for the m rows, one string per row: the instance file's :constraints in order,
  then \"Row <i>\" for the rows they do not describe.

  given is the instance's :constraints (nil or anything not sequential reads as none); m is the
  number of rows. Returns a vector of m strings; <i> counts from 1, and extra entries are dropped.

  Example:
    (lp-view/page-constraints [\"wood\"] 3)
    ;; => [\"wood\" \"Row 2\" \"Row 3\"]"
  [given m]
  (let [given (if (sequential? given) (vec given) [])]
    (vec (for [i (range m)] (if (< i (count given)) (str (given i)) (str "Row " (inc i)))))))

(defn example
  "The viewer's data for one instance and certificate: certify's verdict and the step-by-step check.

  env is the checking environment (environment); instance and certificate are the files' maps.
  Returns {:id \"certificate\" :kind :optimality :title :story :source :objective-label :variables
  :constraints :instance :certify :steps}: :instance is the standard form with every number as
  text (and a :note when it differs from the input), :certify is certify's verdict {:status
  :objective :sense :kernel-category :message :refused-by :declarations :audit-id :milliseconds},
  :steps is steps on the standard form. Throws as checked-data does on a bad key or shape.

  Example:
    (lp-view/example env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2]})
    ;; => {:id \"certificate\" :kind :optimality :certify {:status :certified :objective \"6\" ...} :steps {...} ...}"
  [env instance certificate]
  (let [checked (checked-data instance certificate)
        standard (#'lp/standard-form checked)
        t0 (System/nanoTime)
        result (lp/certify env checked {:alias 'optimization/lp-view-certificate})
        ms (Math/round (/ (- (System/nanoTime) t0) 1e6))
        n (count (:margins standard)) m (count (:capacities standard))]
    {:id "certificate" :kind :optimality
     :title (:title instance "LP certificate") :story (:story instance "") :source (:source instance "Supplied by the user; not checked.")
     :objective-label (:objective-label instance "objective")
     :variables (page-variables (:variables instance) n)
     :constraints (page-constraints (:constraints instance) m)
     :instance {:matrix (mapv #(mapv q %) (:matrix standard)) :capacities (mapv q (:capacities standard)) :margins (mapv q (:margins standard))
                :plan (mapv q (:plan standard)) :prices (mapv q (:prices standard)) :sense :maximize
                :note (when (not= standard checked)
                        (str (when (= :minimize (:sense checked)) "The cost problem is shown as the maximization of the negated costs. ")
                             (when (seq (:equalities checked)) "Each equality row is shown as two <= rows, its free price split into two nonnegative prices. ")
                             "This is the form the checker proves things about."))}
     :certify {:function "rainbow.or.lp-certificate/certify" :status (:status result) :objective (some-> (:objective result) q)
               :sense (:sense result) :kernel-category (some-> (:kernel/category result) str) :message (when (= :rejected (:status result)) (:message result))
               ;; B-20261103-2: the cost estimate refuses before the kernel sees the certificate
               :refused-by (when (= :rejected (:status result))
                             (if (= :lp-certificate/predicted-over-budget (:error/category result)) "estimate" "kernel"))
               :declarations (vec (for [[nm {:keys [id status axioms]}] (:declarations result)]
                                    {:name (str nm) :id (str id) :status status :axioms (mapv str axioms)}))
               :audit-id (:audit/id result) :milliseconds ms}
     :steps (steps env standard)}))

(defn view-data
  "The data the LP Certificate Viewer reads.

  Arguments as for example. Returns {:generated-by \"lein lp-view\" :generated <time> :theorems
  {:optimality {:name :axioms}} :examples [<example>]}. Throws an ex-info \"negative control
  accepted: <label>; nothing written\" when the kernel accepts one of the negative controls.

  Example:
    (lp-view/view-data env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]} {:plan [3 0] :prices [0 2]})
    ;; => {:generated-by \"lein lp-view\" :theorems {:optimality {:name \"optimization/signed-lp-optimality-certificate-on\" ...}}
    ;;     :examples [{:id \"certificate\" :certify {:status :certified ...} ...}] ...}"
  [env instance certificate]
  (let [e (example env instance certificate)]
    (doseq [[label c] (:controls (:steps e))]
      (when-not (= :rejected (:kernel c)) (throw (ex-info (str "negative control accepted: " (name label) "; nothing written") {:control label}))))
    {:generated-by "lein lp-view" :generated (str (java.time.Instant/now))
     :theorems {:optimality {:name "optimization/signed-lp-optimality-certificate-on"
                             :axioms (mapv str (kernel/axioms env 'optimization/signed-lp-optimality-certificate-on))}}
     :examples [e]}))

(defn first-failing-step
  "nil, or the first comparison of an example's :steps that the kernel refused, as one line of text,
  in the order of the page's step-by-step check: a row over its capacity, a negative plan entry, a
  column whose price does not cover its margin, a negative price, then unequal objectives. Rows are
  numbered from 1 and columns are named as on the page (B-20261105-8).

  Takes one example map (an element of view-data's :examples; its :steps and :variables are read).
  Returns nil when no comparison was refused, else one of:
    \"row i, use a <= capacity c\"            \"plan x = v >= 0\"
    \"x, column price p >= margin m\"         \"row i, price yi = v >= 0\"
    \"objective, plan value a = bound b (gap g)\"

  Example (env: environment; row 2 is over its capacity, as in view_lp_test):
    (lp-view/first-failing-step
      (first (:examples (lp-view/view-data env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 1]}
                                           {:plan [4 0] :prices [1 1]}))))
    ;; => \"row 2, use 4 <= capacity 3\""
  [{:keys [steps variables]}]
  (let [refused? #(not= :checked (:kernel %))
        column (fn [j] (or (:name (get variables j)) (str "x" (inc j))))]
    (or (some (fn [{:keys [index activity capacity within-capacity]}]
                (when (refused? within-capacity)
                  (str "row " (inc index) ", use " (:value activity) " <= capacity " capacity)))
              (:rows steps))
        (some (fn [{:keys [index plan plan-nonnegative]}]
                (when (refused? plan-nonnegative)
                  (str "plan " (column index) " = " plan " >= 0")))
              (:columns steps))
        (some (fn [{:keys [index margin column-price covers-margin]}]
                (when (refused? covers-margin)
                  (str (column index) ", column price " (:value column-price) " >= margin " margin)))
              (:columns steps))
        (some (fn [{:keys [index price price-nonnegative]}]
                (when (refused? price-nonnegative)
                  (str "row " (inc index) ", price y" (inc index) " = " price " >= 0")))
              (:rows steps))
        (when (and (:objectives-equal steps) (refused? (:objectives-equal steps)))
          (str "objective, plan value " (get-in steps [:primal-objective :value]) " = bound "
               (get-in steps [:dual-objective :value]) " (gap " (:gap steps) ")")))))

(defn certify-line
  "The certify part of lp-view's last line, from the page's :certify map: the objective when
  certified; otherwise the refusal's category and message, and for a refusal by the cost estimate
  (B-20261103-2) that the kernel never saw it and how to have the kernel decide. Given the example
  too, a kernel refusal leads with the first comparison that fails (first-failing-step,
  B-20261105-8: the kernel category alone, such as :kernel/type-mismatch, reads like an internal
  error).

  Takes the :certify map of an example ({:status :objective :kernel-category :message :refused-by})
  and, optionally, the example itself (the one-argument arity passes nil). Returns one line of
  text, blank parts left out:
    \"certify: certified <objective>\"
    \"certify: rejected -- first failing step: <step> -- kernel category <category> (<message>)\"
        (a kernel refusal, the example given)
    \"certify: rejected <category> <message>\"  (otherwise; the cost estimate's refusal says more)

  Example:
    (lp-view/certify-line {:status :certified :objective \"6\"})
    ;; => \"certify: certified 6\""
  ([certified] (certify-line certified nil))
  ([{:keys [status objective kernel-category message refused-by]} example]
   (let [step (when (and example (= :rejected status) (not= "estimate" refused-by)) (first-failing-step example))]
     (string/join
      " " (remove string/blank?
                  (cond
                    (= "estimate" refused-by)
                    ["certify: rejected by the cost estimate, before the kernel checked it --" message
                     "-- lp-view runs certify with its default budget and cannot change it; to have the kernel decide,"
                     "call (rainbow.or.lp-certificate/certify env data {:preflight? false}) from the library."]
                    step
                    ["certify: rejected -- first failing step:" step
                     (when (or kernel-category (not (string/blank? message)))
                       (str "--" (when kernel-category (str " kernel category " kernel-category))
                            (when-not (string/blank? message) (str " (" message ")"))))]
                    :else
                    [(str "certify: " (name status)) (when (= :certified status) objective) kernel-category message]))))))

(def ^:private unknown-key-check
  (str "Check the spelling: the instance keys are :matrix :capacities :margins, optionally :sense and "
       ":equalities [{:row :value}], with page text :title :story :source :objective-label :variables "
       "[{:name :label}] :constraints; the certificate keys are :plan :prices :equality-prices. "
       "Nothing was checked or written."))

(def ^:private usage
  "usage: lein lp-view <instance.edn> <certificate.edn> [out-dir] [--checkpoint path] [--offline]")

(defn- failure
  "An ex-info carrying the FAIL line lp-view prints: what failed, why, and what to check."
  [what why check]
  (ex-info why {:lp-view/fail {:what what :why why :check check}}))

(defn- read-map
  "The one EDN map in the file at path (read by rainbow.edn-text/read-one: a leading byte order mark is
  skipped, a second form is refused), or a failure naming the file."
  [role path]
  (let [what (str role " " path) file (io/file path)]
    (when-not (.exists file)
      (throw (failure what "no such file" (str "Check the path of the " role " file."))))
    (when-not (.isFile file)
      (throw (failure what "not a file" (str "Name the " role " EDN file, not a directory."))))
    (let [text (try (slurp file)
                    (catch Exception e
                      (throw (failure what (str "not readable: " (or (.getMessage e) (.getName (class e))))
                                      "Check that the file is readable."))))
          ;; B-20261110-1, B-20261109-1: a leading byte order mark is skipped, a second form is refused, and
          ;; the bracket advice is given only when the reader ran out of text
          value (try (edn-text/read-one text)
                     (catch Exception e
                       (let [{:edn-text/keys [problem eof? line]} (ex-data e)
                             message (or (.getMessage e) (.getName (class e)))]
                         (throw (cond (= :more-than-one-form problem)
                                      (failure what message (str "Keep only the " role " map in the file; lp-view reads one map from each file."))
                                      (and (= :unreadable problem) (not eof?))
                                      (failure what (str "not readable EDN on line " line ": " message)
                                               (str "Check the EDN on line " line ", where the reader stopped."))
                                      :else
                                      (failure what (str "not readable EDN: " message)
                                               "Check that the file is complete EDN, with every bracket closed."))))))]
      (when-not (map? value)
        (throw (failure what (str "not an EDN map but " (if (nil? value) "an empty file" (pr-str (type value))))
                        (if (= "instance" role)
                          "The instance is a map {:matrix [[..]] :capacities [..] :margins [..]}."
                          "The certificate is a map {:plan [..] :prices [..]}."))))
      value)))

(defn- load-environment [path]
  (try (environment path)
       (catch Exception e
         (throw (failure (str "--checkpoint " path) (or (.getMessage e) (.getName (class e)))
                         (str "Check that --checkpoint names a kernel checkpoint (.edn.gz) that exists; "
                              "without the flag lp-view uses " default-checkpoint ", run from the Rainbow directory."))))))

(defn usage-problem
  "What is wrong with an lp-view command line, or nil: more than three positional arguments, an
  unknown option, --checkpoint without a path or given twice (B-20261031-2: an unknown option was
  ignored, so a misspelt --checkpoint certified against the default checkpoint).

  args are the command-line strings after `lein lp-view`. Returns the problem as a string, or
  nil. (No certificate named is not reported here; run prints the usage line for it.)

  Example:
    (lp-view/usage-problem [\"instance.edn\" \"certificate.edn\" \"out\" \"--ofline\"])
    ;; => \"unknown option --ofline (the options are --checkpoint <path> and --offline)\""
  [args]
  (let [[pos] (view/parse-args args #{"--offline"})]
    (or (when (> (count pos) 3)
          (str "more than an instance, a certificate and an output directory: " (string/join " " pos)))
        (loop [[a & more] args seen #{}]
          (cond (nil? a) nil
                (= "--offline" a) (recur more seen)
                (= "--checkpoint" a)
                (cond (or (nil? (first more)) (string/starts-with? (first more) "-"))
                      (str "--checkpoint needs a path -- Write --checkpoint <path to checkpoint.edn.gz>, or leave the flag out to use "
                           default-checkpoint ".")
                      (seen a) "--checkpoint given twice"
                      :else (recur (rest more) (conj seen a)))
                (string/starts-with? a "-") (str "unknown option " a " (the options are --checkpoint <path> and --offline)")
                :else (recur more seen))))))

(defn run
  "lein lp-view: reads the files, checks the certificate, writes the page; returns the exit code (0
  certified, 1 refused or failed, 2 usage). A usage error (no certificate named, an extra argument,
  an unknown option, --checkpoint without a path) prints what is wrong and the usage line, and checks
  nothing. A file that is missing or not EDN, data of the wrong shape and a checkpoint that does not
  replay each print one FAIL line saying what to check, and nothing is written.

  args are <instance.edn> <certificate.edn> [out-dir, default \"lp-view\"] [--checkpoint path]
  [--offline]. When the certificate is checked, certified or not, it writes out-dir/index.html and
  out-dir/lp-view.json and prints `wrote <out-dir>/index.html and lp-view.json; ` followed by
  certify-line of the certify map and the example (a kernel refusal names its first failing step).

  Example:
    (lp-view/run [\"instance.edn\"])
    ;; prints the usage line
    ;; => 2"
  [args]
  (let [[[instance-path certificate-path out] opts] (view/parse-args args #{"--offline"})
        problem (usage-problem args)]
    (cond
      problem (do (println (str "lp-view: " problem)) (println usage) 2)
      (not certificate-path) (do (println usage) 2)
      :else
      (try
        (let [out (or out "lp-view")
              instance (read-map "instance" instance-path)
              certificate (read-map "certificate" certificate-path)
              _ (try (checked-data instance certificate)
                     (catch clojure.lang.ExceptionInfo e
                       (throw (failure (str instance-path " " certificate-path)
                                       (str (.getMessage e) " (" (:error/category (ex-data e)) ")")
                                       (if (= :lp-certificate/unknown-key (:error/category (ex-data e)))
                                         unknown-key-check
                                         (str "Check that :plan has one entry per column (:margins), :prices one per row "
                                              "(:capacities), each :matrix row one per column, and that every number is "
                                              "an exact rational such as 3 or 3/2."))))))
              env (load-environment (:checkpoint opts default-checkpoint))
              data (try (view-data env instance certificate)
                        (catch Exception e
                          (throw (failure (str instance-path " " certificate-path) (or (.getMessage e) (.getName (class e)))
                                          "Nothing was written; check the instance and certificate files."))))
              example (first (:examples data))
              {:keys [status] :as certified} (:certify example)]
          (try (view/write-page! out "scripts/lp-view.html" "lp-view.json" data (:offline opts))
               (catch Exception e
                 (throw (failure (str "-> " out) (or (.getMessage e) (.getName (class e)))
                                 "Check that the output directory is writable, and run lp-view from the Rainbow directory (it reads scripts/lp-view.html)."))))
          (println "wrote" (str out "/index.html") (str "and lp-view.json; " (certify-line certified example)))
          (if (= :certified status) 0 1))
        (catch clojure.lang.ExceptionInfo e
          (if-let [{:keys [what why check]} (:lp-view/fail (ex-data e))]
            (println "FAIL lp-view" what "--" why "--" check)
            (println "FAIL lp-view --" (.getMessage e) "-- Check the instance, certificate and --checkpoint arguments."))
          1)
        (catch Exception e
          (println "FAIL lp-view --" (or (.getMessage e) (.getName (class e)))
                   "-- Check the instance, certificate and --checkpoint arguments.")
          1)))))

(defn -main
  "The `lein lp-view` command (`lein run -m rainbow.view.lp`): runs run on the command-line
  arguments and exits the JVM with its code, after shutting down the agent thread pools.

  The arguments are <instance.edn> <certificate.edn> [out-dir, default lp-view] [--checkpoint
  path, default default-checkpoint] [--offline]. It writes out-dir/index.html and
  out-dir/lp-view.json and prints one `wrote ...; certify: ...` line. Exit 0 when the certificate
  is certified, 1 when it is refused (the page is still written) or an input fails (one FAIL
  lp-view line, nothing written), 2 on a usage error (the usage line). Never returns.

  Example:
    ;; instance.edn: {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1]}
    ;; certificate.edn: {:plan [3 0] :prices [0 2]}
    lein lp-view instance.edn certificate.edn
    ;; => prints wrote lp-view/index.html and lp-view.json; certify: certified 6; exit 0"
  [& args]
  (let [code (run args)]
    (shutdown-agents)
    (System/exit code)))

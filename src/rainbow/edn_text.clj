(ns rainbow.edn-text
  "The one EDN value in the text of a file a user hands to a command, read the same way by every such
  reader: lein verify --bundle and lein share-bundle (rainbow.main/read-bundle), lein explore's source,
  --lean, --loop and --loop-report files (rainbow.view) and lein lp-view's instance and certificate
  (rainbow.view.lp). B-20261110-1, B-20261109-1.

  - A single leading U+FEFF is skipped. It is the UTF-8 byte order mark that Windows Notepad and some
    other editors write at the start of a file; it marks the encoding and is not EDN content. The EDN
    reader takes it for a symbol, so a valid bundle was refused as holding 'more than one EDN form'
    and a valid LP instance as 'not an EDN map'. Skipping it is safe: the value read is exactly the
    value of the file without the mark, and every file read here must hold a map, which cannot begin
    with that character. Only one mark is skipped, and only at the very start.
  - The first form is read with a pushback reader, and anything after it but whitespace and comments
    is refused (edn/read-string read the first form and silently ignored the rest).
  - A read error keeps the reader's own message and says whether the reader ran out of text (a file
    cut short, a bracket never closed) or stopped on something it cannot read (a ratio 1/0, a #=
    dispatch), with the line, so that a caller gives advice about closing brackets only when that is
    the problem.

  Nothing here is trusted: the kernel checks whatever value is read."
  (:require [clojure.edn :as edn]
            [clojure.string :as string]))

(def byte-order-mark
  "U+FEFF, the character a UTF-8 byte order mark (the bytes EF BB BF) decodes to."
  \uFEFF)

(defn without-byte-order-mark
  "text without the one U+FEFF it starts with, if it starts with one; otherwise text unchanged.

  Example:
    (edn-text/without-byte-order-mark \"\\uFEFF{:a 1}\")
    ;; => \"{:a 1}\""
  ^String [^String text]
  (if (and (pos? (.length text)) (= byte-order-mark (.charAt text 0)))
    (subs text 1)
    text))

(defn- unreadable
  "The ex-info for a reader error e, stopped on line: the reader's own message, :edn-text/eof? when the
  reader ran out of text."
  [^Throwable e line]
  (let [message (or (.getMessage e) (.getName (class e)))]
    (ex-info message
             {:edn-text/problem :unreadable
              :edn-text/eof? (string/starts-with? message "EOF while reading")
              :edn-text/line line}
             e)))

(defn read-one
  "The one EDN value in text, or nil when text holds none (only whitespace and comments).

  options are clojure.edn/read's (:readers, :default); :eof is not used. A leading U+FEFF is skipped
  (see the namespace docstring). Throws an ex-info whose message the caller can print:
  - :edn-text/problem :more-than-one-form when another form follows the first, with
    :edn-text/line, the line on which the first form ends;
  - :edn-text/problem :unreadable when the reader stops, with the reader's own message (such as
    'EOF while reading' or 'Divide by zero'), :edn-text/eof? true when it ran out of text (cut short,
    a bracket never closed) and false otherwise, and :edn-text/line, the line where it stopped.

  Example:
    (edn-text/read-one \"\\uFEFF{:plan [3 0] :prices [0 2]} ; a comment\\n\")
    ;; => {:plan [3 0] :prices [0 2]}
    (edn-text/read-one \"{:a 1} {:b 2}\")
    ;; throws: the file holds more than one EDN form (another follows the first, which ends on line 1)
    (ex-data (try (edn-text/read-one \"{:a 1/0}\") (catch Exception e e)))
    ;; => {:edn-text/problem :unreadable :edn-text/eof? false :edn-text/line 1}"
  ([text] (read-one {} text))
  ([options ^String text]
   (with-open [in (clojure.lang.LineNumberingPushbackReader.
                   (java.io.StringReader. (without-byte-order-mark text)))]
     (let [eof (Object.)
           options (assoc options :eof eof)
           ;; a line-numbering reader wraps an error in a ReaderException; report the error itself
           read! #(try (edn/read options in)
                       (catch clojure.lang.EdnReader$ReaderException e
                         (throw (unreadable (or (.getCause e) e) (.getLineNumber in))))
                       (catch RuntimeException e
                         (throw (unreadable e (.getLineNumber in)))))
           value (read!)]
       (when-not (identical? eof value)
         (let [line (.getLineNumber in)]
           (when-not (identical? eof (read!))
             (throw (ex-info (str "the file holds more than one EDN form (another follows the first, which ends on line "
                                  line ")")
                             {:edn-text/problem :more-than-one-form :edn-text/line line})))
           value))))))

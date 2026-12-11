(ns rainbow.or.lp-certificate
  "Turn numeric LP data into a kernel-checked optimality certificate.

  This is the per-instance end of the verified-optimization pipeline. The
  expensive theorem -- `optimization/signed-lp-optimality-certificate-on`, proved
  once for every matrix, cost vector, dual vector, row list and column list -- is
  reused unchanged. What happens per instance is only arithmetic:

    * every coefficient is encoded as an exact signed rational, so negative costs
      and negative coefficients are ordinary data rather than a special case;
    * every feasibility, dual-feasibility and nonnegativity condition is decided
      by `signed/decide-at-most`, and reflexivity records that the decision
      returned true;
    * the resulting facts are folded into the list-quantified hypotheses the
      theorem wants and the kernel checks the instantiation.

  `certify` returns `:certified` only when the kernel accepts. A wrong plan, an
  infeasible plan, a dual vector that does not close the gap, or arithmetic that
  does not reduce all produce `:rejected` with the kernel's own reason -- a
  checker that accepted bad certificates would be worse than no checker.

  Nothing here is trusted. This namespace only BUILDS proof data; the guarantee
  comes from `rainbow.kernel` checking it, and `certify` reports the axiom
  closure so a reader can see the proof rests on nothing."
  (:require [clojure.string :as string]
            [rainbow.canonical :as canonical]
            [rainbow.environment :as environment]
            [rainbow.kernel :as kernel]
            [rainbow.math.logic.function :as function]
            [rainbow.math.milestone-support :as support]
            [rainbow.math.rational.signed.decide-order :as decide-order]
            [rainbow.math.rational.signed.lp-certificate-reflect :as reflect]
            [rainbow.math.rational.signed.lp-duality-on :as lp-on]
            [rainbow.module :as module]))

(def schema-version 1)

(def zero-level [:zero])
(def type-level [:succ zero-level])
(def nat (function/const* 'data/Nat []))
(def bool (function/const* 'data/Bool []))
(def bool-true (function/const* 'data/true []))
(def signed (function/const* 'signed/SignedRational []))
(def signed-zero (function/const* 'signed/zero []))

(defn- app [f & args] (apply function/app f args))
(defn- smul [a b] (app (function/const* 'signed/multiply []) a b))
(defn- sle [a b] (app (function/const* 'signed/at-most []) a b))
(defn- seq-equiv [a b] (app (function/const* 'signed/equivalent []) a b))
(defn- map-sum [f xs]
  (app (function/const* 'signed/map-sum [zero-level]) nat f xs))
(defn- all-at-most [f g xs]
  (app (function/const* 'signed/all-at-most [zero-level]) nat f g xs))

;; ---- encoding numbers -------------------------------------------------------

(defn- numeral [n]
  ;; Surface literals elaborate to compact kernel naturals. Keep coefficients,
  ;; denominator predecessors and index lists independent of numeral magnitude.
  [:nat n])

(defn- nnrat-literal
  "n/d as an nnrat, with d strictly positive. `nnrat/make` takes the denominator
  PREDECESSOR, so a whole number k is `make k 0`."
  [n d]
  (app (function/const* 'nnrat/make []) (numeral n) (numeral (dec d))))

(defn- rational-parts
  "Numerator and denominator of any Clojure rational. `numerator` is defined only
  on Ratio, so whole numbers are handled directly."
  [value]
  (let [exact (rationalize value)]
    (if (ratio? exact)
      [(numerator exact) (denominator exact)]
      [(if (<= Long/MIN_VALUE exact Long/MAX_VALUE)
         (long exact)
         (bigint exact)) 1])))

(defn- signed-literal
  "An exact signed rational from any Clojure rational, negative included. A
  signed value is a Grothendieck pair, so -3 is the pair (0, 3)."
  [value]
  (let [[n d] (rational-parts value)]
    (app (function/const* 'signed/make [])
         (nnrat-literal (max n 0) d)
         (nnrat-literal (max (-' n) 0) d))))

;; ---- encoding vectors as functions on nat indices ---------------------------

(def ^:dynamic *table-encoding*
  "How instance vectors and matrices are written as `nat -> X` functions: :linear (the
  default; nested Nat.rec, O(i) steps to reach entry i) or :binary (a balanced tree of
  index comparisons, O(log n) steps). The encoding is part of the claim's statement, so
  :linear stays the default and existing certificates keep their ids."
  :linear)

(defn- binary-lookup
  "A `nat -> X` function reading a fixed vector by a balanced tree of comparisons of
  the index with absolute midpoints: entry k at index k, the last entry past the end."
  [carrier values]
  (let [motive (function/lam [['ignored bool]] carrier)]
    (letfn [(build [lo values]
              (if (= 1 (count values))
                (first values)
                (let [half (quot (count values) 2)
                      mid (+ lo half)]
                  ;; Bool.rec takes the false case first: index < mid goes left
                  (app (function/const* 'data/Bool.rec [type-level])
                       motive
                       (build lo (subvec values 0 half))
                       (build mid (subvec values half))
                       (app (function/const* 'nat/decide-at-most []) [:nat mid] 'lookup-index)))))]
      (function/lam [['lookup-index nat]] (build 0 (vec values))))))

(defn- nat-lookup
  "A `nat -> X` function reading a fixed vector, as nested `Nat.rec`. Index 0
  gives the first entry and any index past the end gives the last, which is
  harmless because the theorems only ever evaluate at listed indices."
  [carrier values]
  (let [values (vec values)
        motive (function/lam [['ignored nat]] carrier)]
    (when (empty? values)
      (throw (ex-info "An LP needs at least one row and one column"
                      {:error/category :lp-certificate/empty-instance})))
    (if (= :binary *table-encoding*)
      (binary-lookup carrier values)
    ;; each level peels one successor, so the tail must scrutinize the
    ;; PREDECESSOR the step bound, not the original index
    (letfn [(build [remaining scrutinee]
              (if (= 1 (count remaining))
                (first remaining)
                (app (function/const* 'data/Nat.rec [type-level])
                     motive
                     (first remaining)
                     (function/lam [['predecessor nat] ['ignored carrier]]
                                   (build (subvec remaining 1) 'predecessor))
                     scrutinee)))]
      (function/lam [['lookup-index nat]] (build values 'lookup-index))))))

(defn- index-range
  "The list of index numerals `from` (inclusive) to `to` (exclusive)."
  [from to]
  (reduce (fn [tail index]
            (app (function/const* 'data/cons [type-level]) nat
                 (numeral index) tail))
          (app (function/const* 'data/nil [type-level]) nat)
          (reverse (range from to))))

(defn- index-list [count-of] (index-range 0 count-of))

;; ---- discharging conditions by computation ----------------------------------

(defn- decided-at-most [a b]
  (app (function/const* 'signed/decide-at-most-true-sound []) a b
       (app (function/const* 'equality/reflexive [type-level]) bool bool-true)))

(defn- all-at-most-proof
  "Folds one decided comparison per index into the list-quantified hypothesis.

  `signed/all-at-most` recurses on the TAIL, so the proof for index i is built
  against the suffix after i, not against the prefix before it."
  [f g index-count]
  (reduce
   (fn [rest-proof index]
     (let [head (numeral index)
           tail (index-range (inc index) index-count)]
       (app (function/const* 'signed/all-at-most-cons [zero-level])
            nat f g head tail
            (decided-at-most (app f head) (app g head))
            rest-proof)))
   (app (function/const* 'signed/all-at-most-empty [zero-level]) nat f g)
   (reverse (range index-count))))

(defn- pos [v] (app (function/const* 'signed/positive []) v))
(defn- neg [v] (app (function/const* 'signed/negative []) v))
(defn- radd [a b] (app (function/const* 'nnrat/add []) a b))
(defn- rnum [v] (app (function/const* 'nnrat/numerator []) v))
(defn- rden [v] (app (function/const* 'nnrat/denominator []) v))
(defn- nmul [a b] (app (function/const* 'nat/multiply []) a b))

(defn- computed-equivalence
  "Both sides reduce to concrete pairs, so the cross product of the equivalence
  is an identity between two numerals."
  [left right]
  (app (function/const* 'equality/reflexive [type-level]) nat
       (nmul (rnum (radd (pos left) (neg right)))
             (rden (radd (pos right) (neg left))))))

;; ---- the instance ------------------------------------------------------------

(defn- candidate-binders
  "The binders of a statement about EVERY feasible, nonnegative candidate plan."
  [{:keys [b rows cols row-activity zero-on]}]
  [['candidate (function/arrow nat signed)]
   ['candidate-feasible (all-at-most (row-activity 'candidate) b rows)]
   ['candidate-nonnegative (all-at-most (zero-on) 'candidate cols)]])

(defn- instance-terms [{:keys [matrix capacities margins plan prices]}]
  (let [row-count (count capacities)
        column-count (count margins)
        signed-vector (fn [values] (nat-lookup signed (mapv signed-literal values)))
        M (nat-lookup (function/arrow nat signed)
                      (mapv signed-vector matrix))
        b (signed-vector capacities)
        c (signed-vector margins)
        x (signed-vector plan)
        y (signed-vector prices)
        rows (index-list row-count)
        cols (index-list column-count)
        row-activity (fn [f]
                       (function/lam
                        [['i nat]]
                        (map-sum (function/lam [['j nat]]
                                               (smul (app (app M 'i) 'j)
                                                     (app f 'j)))
                                 cols)))
        dual-price (function/lam
                    [['j nat]]
                    (map-sum (function/lam [['i nat]]
                                           (smul (app (app M 'i) 'j)
                                                 (app y 'i)))
                             rows))
        zero-on (fn [] (function/lam [['ignored nat]] signed-zero))
        objective (fn [f]
                    (map-sum (function/lam [['j nat]]
                                           (smul (app c 'j) (app f 'j)))
                             cols))]
    {:M M :b b :c c :x x :y y :rows rows :cols cols
     :row-count row-count :column-count column-count
     :row-activity row-activity :dual-price dual-price
     :zero-on zero-on :objective objective
     :dual-objective (map-sum (function/lam [['i nat]]
                                            (smul (app b 'i) (app y 'i)))
                              rows)}))

(defn- objective-value [{:keys [margins plan]}]
  (reduce +' 0 (map *' (map rationalize margins) (map rationalize plan))))

;; ---- problem sense ----------------------------------------------------------
;;
;; The theorems are stated for `maximize margins . plan subject to
;; matrix * plan <= capacities`. A cost problem is the same problem with the
;; objective negated, which is ordinary data here rather than a second theorem,
;; because signed coefficients are already the norm. A COVERING constraint
;; `a . x >= v` is likewise `(-a) . x <= -v`; the caller writes it that way and
;; nothing downstream changes.

(defn- minimizing? [instance] (= :minimize (:sense instance)))

;; ---- keys nothing here reads --------------------------------------------------
;;
;; B-20261104-1: every reader below takes the fields it knows and ignores the rest,
;; so a misspelt optional key changed the LP that was checked without a word:
;; `:sence :minimize` certified the plan for MAXIMIZE, and `:equality` for
;; :equalities dropped the equality row. A key outside these sets is refused,
;; naming the nearest known key when the key looks like a misspelling of it
;; (B-20261108-1: a key like nothing known got a 'did you mean' for an unrelated key).

(def instance-keys
  "The keys of an LP instance: :matrix :capacities :margins, optionally :sense and :equalities."
  #{:matrix :capacities :margins :sense :equalities})

(def certificate-keys
  "The keys of an LP certificate: :plan :prices, and :equality-prices when there are equalities."
  #{:plan :prices :equality-prices})

(def equality-keys "The keys of one entry of :equalities." #{:row :value})

(defn- key-name [k] (if (or (keyword? k) (symbol? k)) (name k) (str k)))

(defn- edit-distance
  "The number of single-letter insertions, deletions, substitutions and swaps of two adjacent
  letters that turn a into b (optimal string alignment distance). A swap counts as one edit, so
  :plna is one edit from :plan (B-20261108-1: misspelt-key? now decides whether a refusal
  suggests a key, and a swapped pair is the commonest misspelling)."
  [^String a ^String b]
  (let [n (count b)]
    (peek (first
           (reduce (fn [[previous before] i]
                     [(reduce (fn [row j]
                                (let [best (min (inc (peek row)) (inc (previous (inc j)))
                                                (+ (previous j) (if (= (.charAt a i) (.charAt b j)) 0 1)))]
                                  (conj row (if (and (pos? i) (pos? j)
                                                     (= (.charAt a i) (.charAt b (dec j)))
                                                     (= (.charAt a (dec i)) (.charAt b j)))
                                              (min best (inc (before (dec j))))
                                              best))))
                              [(inc i)] (range n))
                      previous])
                   [(vec (range (inc n))) nil] (range (count a)))))))

(defn nearest-key
  "The key of `known` whose name is closest to the name of `k` (edit distance, ties
  broken alphabetically), or nil when `known` is empty.

  k and the members of known are keywords, symbols or anything str turns into a name.

  Example:
    (lp/nearest-key :sence lp/instance-keys)
    ;; => :sense"
  [k known]
  (let [s (key-name k)]
    (first (sort-by (fn [c] [(edit-distance s (key-name c)) (key-name c)]) known))))

(defn misspelt-key?
  "True when `k` is not in `known` but is within a few edits of a known key: at most
  two fifths of the longer name, and at least one (a swap of two adjacent letters is one
  edit). Used where a map may carry metadata that is deliberately left out (the LP report
  verifiers), so that only a key that looks like a misspelling is refused there, and by
  unknown-key to decide whether to suggest a key.

  k is a key and known a set of keys. Returns true or false (false for a key in known, and when
  known is empty).

  Example:
    (lp/misspelt-key? :sence #{:sense :matrix})
    ;; => true"
  [k known]
  (boolean (when-let [c (and (not (contains? known k)) (nearest-key k known))]
             (<= (edit-distance (key-name k) (key-name c))
                 (max 1 (long (* 2/5 (max (count (key-name k)) (count (key-name c))))))))))

(defn unknown-key
  "nil when every key of the map `m` is in `known`; otherwise {:key k :nearest c :message s}
  for the first unknown key k (in printed order). c is the nearest known key when k looks
  like a misspelling of it (misspelt-key?), and the message then asks \"did you mean c?\";
  otherwise c is nil and the message says k is not a key that is read (B-20261108-1: a key
  like nothing known, :zzz, got \"did you mean :sense?\"). A key that is not a keyword (a
  string \"sense\") is answered that keys are keywords. `what` names the map in the message
  (\"instance key\", \"key\"); the optional `where` is added to it as \" in <where>\" (such
  as \"equality 0\"), and the optional `reader` names what does not read the key (\"lp-view\").

  Example:
    (lp/unknown-key {:sence :minimize :matrix [[1]]} lp/instance-keys \"instance key\")
    ;; => {:key :sence :nearest :sense :message \"unknown instance key :sence; did you mean :sense?\"}
    (lp/unknown-key {:zzz 1 :matrix [[1]]} lp/instance-keys \"instance key\" nil \"lp-view\")
    ;; => {:key :zzz :nearest nil :message \"unknown instance key :zzz; it is not a key lp-view reads\"}"
  ([m known what] (unknown-key m known what nil nil))
  ([m known what where] (unknown-key m known what where nil))
  ([m known what where reader]
   (when-let [k (first (sort-by pr-str (remove #(contains? known %) (keys m))))]
     (let [c (when (misspelt-key? k known) (nearest-key k known))
           example (first (sort-by key-name known))]
       {:key k :nearest c
        :message (str "unknown " what " " (pr-str k) (when where (str " in " where)) "; "
                      (cond
                        (and c (keyword? k)) (str "did you mean " (pr-str c) "?")
                        c (str "keys are keywords: did you mean " (pr-str c) "?")
                        (and (not (keyword? k)) example) (str "keys are keywords, such as " (pr-str example))
                        reader (str "it is not a key " reader " reads")
                        :else "it is not a key that is read here"))}))))

(defn misspelt-key
  "Like unknown-key, but only for a key that looks like a misspelling of a known one
  (misspelt-key?): for maps that may carry metadata nothing reads. Returns nil or the same
  {:key :nearest :message} map; a key far from every known key is let through.

  Example:
    (lp/misspelt-key {:sence :minimize :generated-by \"solver\"} #{:sense :matrix} \"instance key\")
    ;; => {:key :sence :nearest :sense :message \"unknown instance key :sence; did you mean :sense?\"}"
  ([m known what] (misspelt-key m known what nil))
  ([m known what where]
   (unknown-key (select-keys m (filter #(or (contains? known %) (misspelt-key? % known)) (keys m)))
                known what where)))

(defn- unknown-key-refusal
  "The :lp-certificate/unknown-key refusal for the first unknown key of the
  instance (merged with its certificate) or of one of its equalities, or nil."
  [instance]
  (let [known (into instance-keys certificate-keys)
        refuse (fn [{:keys [key nearest message]} field]
                 {:status :rejected :error/category :lp-certificate/unknown-key :field field
                  :message (str message (when-not (string/ends-with? message "?") ".")
                                " The keys are " (string/join " " (map pr-str (sort known)))
                                ", and {:row :value} in each equality; a key nothing reads would change the LP that is checked.")
                  :key key :nearest nearest})]
    (or (some-> (unknown-key instance known "key") (refuse :instance))
        (when (sequential? (:equalities instance))
          (some (fn [[i e]] (when (map? e) (some-> (unknown-key e equality-keys "key" (str "equality " i)) (refuse :equalities))))
                (map-indexed vector (:equalities instance)))))))

(defn- refuse-unknown-keys!
  "Throws the unknown-key refusal as an ex-info (for the readers that return data
  rather than a refusal: standard-form, preflight)."
  [instance]
  (when (map? instance)
    (when-let [r (unknown-key-refusal instance)]
      (throw (ex-info (:message r) (dissoc r :status))))))

(def ^:private vector-fields
  [:matrix :capacities :margins :plan :prices :equalities :equality-prices])

(defn- non-vector-field-refusal
  "The :lp-certificate/shape-mismatch refusal for the first vector field of the
  instance that is present but not sequential (a number, keyword, map or string), or
  nil. Every count, mapv or concat over those fields comes after this check
  (B-20261116-2: a scalar :capacities threw from count before it ran)."
  [instance]
  (some (fn [field]
          (let [value (get instance field)]
            (when-not (or (nil? value) (sequential? value))
              {:status :rejected :error/category :lp-certificate/shape-mismatch :field field
               :message (str (pr-str field) " must be a vector, not " (pr-str value) ".")
               :actual value})))
        vector-fields))

(defn- refuse-non-vector-fields!
  "Throws the non-vector-field refusal as an ex-info, for the public readers that
  return data rather than a refusal (preflight, integer-scale and so integerize),
  which threw a raw exception from count, mapv or concat (B-20261116-2)."
  [instance]
  (when (map? instance)
    (when-let [r (non-vector-field-refusal instance)]
      (throw (ex-info (:message r) (dissoc r :status))))))

;; An EQUALITY row a . x = v is the pair a . x <= v and (-a) . x <= -v, and its
;; dual price is FREE rather than nonnegative. Splitting the free price p into
;; max(p,0) and max(-p,0) gives the two nonnegative prices the theorems require
;; while reproducing the free-dual semantics exactly: the contribution to column
;; j is a_j*y+ + (-a_j)*y- = a_j*(y+ - y-) = a_j*p, and to the dual objective
;; v*y+ + (-v)*y- = v*p.
(defn- expand-equalities
  [{:keys [equalities equality-prices matrix capacities prices] :as instance}]
  (if (empty? equalities)
    instance
    (do
      (when-not (= (count equalities) (count equality-prices))
        (throw (ex-info "Every equality needs exactly one free dual price"
                        {:error/category :lp-certificate/equality-price-mismatch
                         :equalities (count equalities)
                         :equality-prices (count equality-prices)})))
      (let [rows (mapcat (fn [{:keys [row]}] [(vec row) (mapv -' row)]) equalities)
            values (mapcat (fn [{:keys [value]}] [value (-' value)]) equalities)
            split (mapcat (fn [price]
                            (let [p (rationalize price)]
                              [(max p 0) (max (-' p) 0)]))
                          equality-prices)]
        (-> instance
            (assoc :matrix (into (vec matrix) rows)
                   :capacities (into (vec capacities) values)
                   :prices (into (vec prices) split))
            (dissoc :equalities :equality-prices))))))

(defn- standard-form
  "The maximization instance over `<=` rows that the theorems are proved about.
  Throws :lp-certificate/unknown-key for a key no reader knows (B-20261104-1)."
  [instance]
  (refuse-unknown-keys! instance)
  (let [expanded (expand-equalities instance)]
    (if (minimizing? expanded)
      (update expanded :margins #(mapv -' %))
      expanded)))

;; ---- predicting cost before paying it ---------------------------------------
;;
;; What the :reductions budget bounds is the fuel ONE kernel counter spends: a
;; conversion's lazy steps, one whnf, or the arguments of one native nat
;; operation. Naturals are [:nat n] literals and nat/add, nat/multiply and
;; nat/decide-at-most compute on them natively, one step each AT ANY MAGNITUDE,
;; and every nested native operation evaluates its arguments on a fresh
;; allowance. So no counter ever sees the size of a number. What a counter does
;; see grows with the instance's SHAPE: the vectors are nested Nat.rec lookups, and
;; reaching a later row or column is a longer chain of steps.
;;
;; (Until B-20261102-5 this model charged each comparison by the magnitude of its
;; cross products, as unary naturals would cost. With native literals that
;; refused a 1x1 certificate with a -2^63 margin that the kernel checks in about
;; 30 ms, no counter spending more than 77 steps of fuel.)
;;
;; Measured 2026-11-03 by recording the lowest fuel any kernel counter reached
;; while certify and bound checked 36 instances, 1x1 to 12x12, entries up to
;; 2^200, dense and 70% zero (and certify {:proof :reflection} the 30 up to 6x6 and
;; 4x8): the most fuel any counter spent was 77 at 1x1 to 4x4, 92 at 1x8 and 8x1,
;; 113 at 8x8 and 149 at 12x12 (composed proof and bound), and 85 to 174 by
;; reflection. Magnitude and zeros changed nothing, to the step, and every instance
;; certified again at 1.25x its measured figure. Nothing larger than 12x12 was
;; measured; the per-index term extrapolates from there. Script and log:
;; artifacts/fix-lp-preflight-estimate/measure.clj, measure.log.

(def ^:private refusal-margin
  "How far past the budget an estimate must be before it is treated as decisive.
  Kept from the magnitude model: the shape model below over-predicts by 1.2x to
  2.6x, so fifty-fold still refuses only what the kernel would refuse."
  50)

(def ^:private base-cost
  "Fuel for the simplest comparison, rounded up from the measured 77 (85 by reflection)."
  100)

(def ^:private cost-per-index
  "Extra fuel per row and per column, rounded up from the steepest measured slope
  (reflection, 1x8: 174). Deliberately an OVER-estimate."
  12)

(defn preflight
  "Estimate the most fuel one kernel counter will spend checking the certificate.

  The kernel's budget applies to each counter separately, so this -- not the total
  work -- is what the ceiling bites on. Returns the estimate, the budget it was
  compared against, and whether the instance is predicted to fit. Costs no kernel
  work, so it is safe to call before deciding whether to try. The estimate depends
  on the number of rows (equalities count twice) and columns only: the kernel
  computes on numbers of any size in one step.

  instance is an LP instance (with or without its certificate); budget defaults to
  kernel/*reduction-budget*. Returns {:rows :columns :estimated-reductions :budget :verdict},
  :verdict being :fits (under the budget), :marginal (under fifty times it) or :over-budget.
  Throws an ex-info with :error/category :lp-certificate/unknown-key for a misspelt key, or
  :lp-certificate/shape-mismatch (with :field) for a field such as :capacities that is not a
  vector.

  Example:
    (lp/preflight {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]} 1000000)
    ;; => {:rows 2 :columns 2 :estimated-reductions 148 :budget 1000000 :verdict :fits}"
  ([instance] (preflight instance kernel/*reduction-budget*))
  ([instance budget]
   ;; the unknown-key refusal first, as shape-problem orders them
   (refuse-unknown-keys! instance)
   (refuse-non-vector-fields! instance)
   (let [{:keys [capacities margins]} (standard-form instance)
         rows (count capacities) cols (count margins)
         estimate (+ base-cost (* cost-per-index (+ rows cols)))]
     {:rows rows
      :columns cols
      :estimated-reductions estimate
      :budget budget
      ;; Refusing an instance that would really check is far worse than letting
      ;; a doomed one grind, so :over-budget is reserved for a miss of fifty-fold
      ;; or more; anything closer goes to the kernel, which is the authority.
      :verdict (cond (< estimate budget) :fits
                     (< estimate (*' refusal-margin budget)) :marginal
                     :else :over-budget)})))

;; ---- removing denominators before they multiply -----------------------------
;;
;; Unreduced denominators grow as d^n over n terms. That put fractional instances
;; out of reach while naturals were unary; with native literals it costs no fuel
;; (see the cost model above), but scaling is still how a caller gets integral data.
;;
;; Scaling the instance to integers removes that entirely, and it is EXACT
;; rather than approximate. With D the lcm of every denominator present, scale
;; the matrix, plan and prices by D, and the capacities and margins by D^2:
;;
;;   primal    A x <= b        becomes  (DA)(Dx) <= D^2 b    -- both sides * D^2
;;   dual      A' y >= c       becomes  (DA)'(Dy) >= D^2 c   -- both sides * D^2
;;   objective c . x <= b . y  becomes  D^3 (c . x) <= D^3 (b . y)
;;
;; Both sides of the objective comparison scale by the SAME D^3, so the proved
;; relation is the original one and the reported numbers divide back exactly.
;; The certificate is then a statement about the scaled data, which is why the
;; scale factor is reported rather than hidden.

(defn- denominator-of [value] (second (rational-parts value)))

(defn integer-scale
  "The exact lcm of every denominator; 1 when the data is integral.

  Returns a Long when the scale fits, preserving existing small-scale serialized
  identities, and a BigInt otherwise. Large exact denominators must not overflow
  preflight or integerization.

  Reads every number of the instance and its certificate: :matrix :capacities :margins :plan
  :prices, each equality's :row and :value, and :equality-prices. Throws an ex-info with
  :error/category :lp-certificate/shape-mismatch (with :field) when one of those fields is not
  a vector; the entries themselves are not checked here (shape-problem does that).

  Example:
    (lp/integer-scale {:matrix [[1/2 1/3]]})
    ;; => 6"
  [{:keys [matrix capacities margins plan prices equalities equality-prices] :as instance}]
  (refuse-non-vector-fields! instance)
  (let [scale
        (reduce (fn [acc value]
                  (let [d (denominator-of value)]
                    (quot (*' acc d) (.gcd (biginteger acc) (biginteger d)))))
                1
                ;; Equalities and free prices carry denominators too.
                (concat (apply concat matrix) capacities margins plan prices
                        (mapcat :row equalities)
                        (map :value equalities)
                        equality-prices))]
    (if (<= scale Long/MAX_VALUE) (long scale) (bigint scale))))

(defn integerize
  "Rescale to integer data, returning the instance and the scale used.

  A no-op on integral data -- scale 1 leaves every coefficient identical, so an
  already-integral instance produces the same proof term and the same audit id.

  Returns [scaled-instance scale]. With D = (integer-scale instance), the matrix, plan, prices,
  equality rows and equality prices are multiplied by D, and the capacities, margins and
  equality values by D^2.

  Example:
    (lp/integerize {:matrix [[1/2]] :capacities [1] :margins [1] :plan [2] :prices [1]})
    ;; => [{:matrix [[1N]] :capacities [4] :margins [4] :plan [4] :prices [2]} 2]"
  [instance]
  (let [d (integer-scale instance)
        dd (*' d d)
        by (fn [k] (partial mapv (fn [v] (*' (rationalize v) k))))]
    (if (= 1 d)
      ;; not merely "multiplies by one" -- returns the very same value, so the
      ;; proof term and audit id are identical rather than merely equivalent
      [instance 1]
      [(cond-> (-> instance
                   (update :matrix (partial mapv (by d)))
                   (update :capacities (by dd))
                   (update :margins (by dd))
                   (update :plan (by d))
                   (update :prices (by d)))
         ;; Equalities must scale too, or the scaled kernel check runs on
         ;; inconsistent data while the inequality part is scaled. expand-equalities
         ;; turns each {:row a :value v} with free price p into matrix rows +-a
         ;; (scale d, like :matrix), capacities +-v (scale dd, like :capacities)
         ;; and prices max(p,0)/max(-p,0) (scale d, like :prices) -- so :row scales
         ;; by d, :value by dd, and :equality-prices by d, identically.
         (seq (:equalities instance))
         (update :equalities
                 (partial mapv #(-> % (update :row (by d)) (update :value (fn [v] (*' (rationalize v) dd))))))
         (seq (:equality-prices instance))
         (update :equality-prices (by d)))
       d])))

(defn- reported
  "Translate the standard-form numbers back into the caller's sense. For a cost
  problem the proved quantity is a LOWER bound: no feasible plan costs less."
  [instance achieved proved]
  (if (minimizing? instance)
    {:achieved (-' achieved) :bound (-' proved) :direction :lower
     :gap (-' achieved proved)}
    {:achieved achieved :bound proved :direction :upper
     :gap (-' proved achieved)}))

(defn certificate-spec
  "The proof data asserting that no feasible plan beats `plan`.

  With {:proof :reflection} the statement is the same and the proof is one
  application of `lp/certificate-check-sound` to the data and `refl true`: the
  kernel runs the certificate checker instead of reading one proof per row and
  column. The default proof composes those per-row proofs, as it always has.

  alias is the declaration name; instance is in standard form (maximize, <= rows, no
  :equalities: certify passes it through standard-form first) with its :plan and :prices.
  Returns {:name alias :universes [] :type :value}, surface terms for the kernel to elaborate and
  check; nothing is checked here. Throws an ex-info with :error/category
  :lp-certificate/empty-instance when a vector is empty.

  Example:
    (lp/certificate-spec 'review/literal-lp {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]})
    ;; => {:name review/literal-lp :universes [] :type [...] :value [...]}"
  ([alias instance] (certificate-spec alias instance nil))
  ([alias instance {:keys [proof]}]
  (let [{:keys [M b c x y rows cols row-count column-count
                row-activity dual-price zero-on objective dual-objective]
         :as terms}
        (instance-terms instance)]
    {:name alias :universes []
     :type
     (function/forall
      (candidate-binders terms)
      (sle (map-sum (function/lam [['j nat]]
                                  (smul (app c 'j) (app 'candidate 'j)))
                    cols)
           (objective x)))
     :value
     (if (= :reflection proof)
       (app (function/const* 'lp/certificate-check-sound [zero-level])
            nat nat M b c x y rows cols
            (app (function/const* 'equality/reflexive [type-level]) bool bool-true))
     (function/lam
      (candidate-binders terms)
      (app (function/const*
            'optimization/signed-lp-optimality-certificate-on [zero-level])
           nat nat M b c x y rows cols
           (all-at-most-proof (row-activity x) b row-count)
           (all-at-most-proof c dual-price column-count)
           (all-at-most-proof (zero-on) x column-count)
           (all-at-most-proof (zero-on) y row-count)
           (computed-equivalence dual-objective (objective x))
           'candidate 'candidate-feasible 'candidate-nonnegative)))})))

(defn value-spec
  "The proof data asserting the certified objective equals a stated number.

  alias and instance as for certificate-spec; the stated number is margins . plan, computed
  exactly. Returns {:name alias :universes [] :type :value}: the type is signed/equivalent of the
  objective and that number, the value a reflexivity proof the kernel checks by computing.

  Example:
    (lp/value-spec 'optimization/lp-instance-optimal-value {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]})
    ;; => {:name optimization/lp-instance-optimal-value :universes [] :type [...] :value [...]}"
  [alias instance]
  (let [{:keys [x objective]} (instance-terms instance)
        value (objective-value instance)
        stated (signed-literal value)]
    {:name alias :universes []
     :type (seq-equiv (objective x) stated)
     :value (computed-equivalence (objective x) stated)}))

(defn- predicted-refusal
  "A refusal built from the cost model, or nil to go ahead and check.

  Only a WIDE miss short-circuits. The model is calibrated rather than exact --
  it OVER-predicts, by 1.2x to 2.6x on the instances it was measured on -- so
  anything within fifty-fold of the budget is handed to the kernel, which is the
  authority. What this catches is a budget far below what even the simplest
  comparison needs, where the kernel would only refuse after doing the work.

  The refusal names the scale factor `integerize` would use. Only integral data
  is ever refused (see below), so that scale is always 1."
  [instance reductions preflight?]
  (when preflight?
    (let [estimate (preflight instance reductions)
          scale (integer-scale instance)]
      ;; ONLY INTEGRAL DATA MAY BE REFUSED. This rule dates from the magnitude
      ;; model, which over-stated fractional data some three thousand fold. The
      ;; shape model treats both alike, but it was measured on integral data, so
      ;; fractional instances still go to the kernel, which decides.
      (when (and (= 1 scale) (= :over-budget (:verdict estimate)))
        {:status :rejected
         :error/category :lp-certificate/predicted-over-budget
         :message (str "Predicted cost " (:estimated-reductions estimate)
                       " far exceeds the reduction budget " reductions
                       ". Raise :reductions.")
         :preflight estimate
         :integer-scale scale}))))

(defn bound-spec
  "The proof data asserting that no feasible plan scores above the dual bound.

  This is the assurance level a partial solve can still reach: it needs the plan
  to be feasible and the prices to be dual feasible, but NOT the gap to be
  closed. A buyer who cannot solve to optimality still learns a number no plan
  can beat.

  alias and instance as for certificate-spec. Returns {:name alias :universes [] :type :value}:
  the type says the plan's objective is at most capacities . prices, the value applies
  optimization/signed-lp-weak-duality-on. Nothing is checked here.

  Example:
    (lp/bound-spec 'optimization/lp-instance-bound {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [2 0] :prices [0 2]})
    ;; => {:name optimization/lp-instance-bound :universes [] :type [...] :value [...]}"
  [alias instance]
  (let [{:keys [M b c x y rows cols row-count column-count
                row-activity dual-price zero-on objective dual-objective]}
        (instance-terms instance)]
    {:name alias :universes []
     :type (sle (objective x) dual-objective)
     :value
     (app (function/const* 'optimization/signed-lp-weak-duality-on [zero-level])
          nat nat M b c x y rows cols
          (all-at-most-proof (row-activity x) b row-count)
          (all-at-most-proof c dual-price column-count)
          (all-at-most-proof (zero-on) x column-count)
          (all-at-most-proof (zero-on) y row-count))}))

(defn universal-bound-spec
  "The proof data asserting that NO feasible plan scores above the dual bound --
  not merely the one that was submitted.

  This is the statement an integer program needs. Every integral plan is in
  particular a feasible plan, so a bound proved over all feasible plans prunes
  the whole branch-and-bound subtree below it. Nothing here mentions
  integrality: the relaxation bound holds because the integral plans are a
  SUBSET of the plans the theorem already quantifies over.

  alias and instance as for certificate-spec (the :plan is not in the statement). Returns {:name alias
  :universes [] :type :value}: the type is a statement over every feasible, nonnegative candidate
  plan. Nothing is checked here.

  Example:
    (lp/universal-bound-spec 'optimization/lp-instance-bound-universal {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [2 0] :prices [0 2]})
    ;; => {:name optimization/lp-instance-bound-universal :universes [] :type [...] :value [...]}"
  [alias instance]
  (let [{:keys [M b c y rows cols row-count column-count
                dual-price zero-on objective dual-objective]
         :as terms}
        (instance-terms instance)]
    {:name alias :universes []
     :type (function/forall (candidate-binders terms) (sle (objective 'candidate) dual-objective))
     :value
     (function/lam
      (candidate-binders terms)
      (app (function/const* 'optimization/signed-lp-weak-duality-on [zero-level])
           nat nat M b c 'candidate y rows cols
           'candidate-feasible
           (all-at-most-proof c dual-price column-count)
           'candidate-nonnegative
           (all-at-most-proof (zero-on) y row-count)))}))

;; ---- scaling bridge (DRAFT, path (a): per-listed-index equivalence fold) -----
;;
;; With integerize? true the kernel checks bound-spec on the SCALED instance:
;; `sle (objective x_s) dual-objective_s`, where the scaled coefficients are baked
;; into signed LITERALS. signed/lp-scaled-objectives-bound transports a
;; bound between FORMAL D^2/D-scaled objectives to the original -- but its premise
;; `checked-left` is `map-sum (\i. multiply (scale D^2 (c i)) (scale D (x i)))`,
;; NOT the literal-baked scaled objective. They are equivalent but NOT
;; definitionally equal (a symbolic-index lambda mismatch; measured :rejected on a
;; direct feed). This fold builds the explicit equivalence per listed index and
;; transports the checked scaled bound into premise, then applies the
;; theorem to certify the ORIGINAL bound-spec over the actual host terms.
;;
;; STATUS (measured 2026-09-10): correct and tamper-evident at one dimension, but
;; past one dimension the per-index scale-of-lookup reductions exhaust the default
;; budget (2 columns: ~22s, :kernel/resource-limit). So this is EXPERIMENTAL and NOT
;; wired into `bound`; rainbow.math.rational.signed.lp-pointwise-bridge replaces the fold.
;; Measurements: the design notes ("IMPLEMENTED + MEASURED").

(defn- sadd [a b] (app (function/const* 'signed/add []) a b))
(defn- signed-scale [d v] (app (function/const* 'signed/scale []) d v))
(defn- rmul [a b] (app (function/const* 'nnrat/multiply []) a b))
(defn- coefficient-of
  ;; the positive rational D = (ap+1)/(adp+1); a whole D is (numeral (dec D))+1 / 1
  [D]
  (app (function/const* 'nnrat/make []) (numeral D) (numeral 0)))
(defn- add-respects [a ah b bh sa sb]
  (app (function/const* 'signed/add-respects-equivalence []) a ah b bh sa sb))
(defn- at-most-respects [a ah b bh sa sb ordered]
  (app (function/const* 'signed/at-most-respects-equivalence []) a ah b bh sa sb ordered))
(defn- signed-equiv-refl [v]
  (app (function/const* 'signed/equivalent-reflexive []) v))
(defn- equiv-trans [a b c ab bc]
  (app (function/const* 'signed/equivalent-transitive []) a b c ab bc))

;; equivalent (map-sum f idxs) (map-sum g idxs), given per-index equivalences.
;; Recurses over the concrete index list, keeping each level's type SYNTACTICALLY
;; in map-sum form so every defeq the kernel performs is only ONE cons deep. A
;; plain outward fold accumulates nested sadd on one side while the goal stays in
;; map-sum form, forcing a full-depth reduction that exhausts the budget on real
;; (lookup + scale + nnrat) endpoints past one dimension. Here each step wraps the
;; add-congruence between the two shallow map-sum-cons unfoldings.
(defn- mapsum-corresponds
  [f g per-index index-count]
  (letfn [(build [idx]
            (if (>= idx index-count)
              ;; nil tail: map-sum f nil defeq map-sum g nil defeq signed-zero
              (signed-equiv-refl (map-sum f (index-range index-count index-count)))
              (let [k (numeral idx)
                    rest (index-range (inc idx) index-count)
                    ms-f-cons (map-sum f (index-range idx index-count))
                    ms-g-cons (map-sum g (index-range idx index-count))
                    ms-f-rest (map-sum f rest) ms-g-rest (map-sum g rest)
                    fk (app f k) gk (app g k)
                    ;; inner : equiv (sadd fk ms-f-rest) (sadd gk ms-g-rest)
                    inner (add-respects fk gk ms-f-rest ms-g-rest
                                        (per-index idx) (build (inc idx)))]
                ;; ms-f-cons defeq (sadd fk ms-f-rest) and (sadd gk ms-g-rest)
                ;; defeq ms-g-cons -- both one cons deep -- so this yields the
                ;; exact map-sum-form equivalence.
                (equiv-trans ms-f-cons (sadd gk ms-g-rest) ms-g-cons
                             inner (signed-equiv-refl ms-g-cons)))))]
    (build 0)))

;; A scaled-side term `smul (c_s k)(x_s k)` and formal
;; `smul (scale D^2 (c k))(scale D (x k))` reduce to the same concrete signed
;; value, so a computed-equivalence discharges each listed index.
(defn- transported-bound-spec
  "DRAFT. Certify the ORIGINAL bound-spec via scaled-objectives bound,
  linking the literal-baked scaled endpoints to the formal scaled endpoints by a
  per-listed-index equivalence fold. `orig`/`scaled` are standard-form instances;
  D>1 is the integer scale."
  [alias orig scaled D]
  (let [ot (instance-terms orig)
        st (instance-terms scaled)
        {:keys [c x b y cols rows objective dual-objective
                column-count row-count]} ot
        d (coefficient-of D)
        d2 (rmul d d)
        ;; runtime scaled endpoints (literal-baked), as in bound-spec on `scaled`
        f-obj (function/lam [['j nat]] (smul (app (:c st) 'j) (app (:x st) 'j)))
        f-dual (function/lam [['i nat]] (smul (app (:b st) 'i) (app (:y st) 'i)))
        ;; formal scaled endpoints over the ORIGINAL lookup functions
        g-obj (function/lam [['j nat]] (smul (signed-scale d2 (app c 'j))
                                             (signed-scale d (app x 'j))))
        g-dual (function/lam [['i nat]] (smul (signed-scale d2 (app b 'i))
                                              (signed-scale d (app y 'i))))
        L-s (map-sum f-obj cols)   checked-left  (map-sum g-obj cols)
        R-s (map-sum f-dual rows)  checked-right (map-sum g-dual rows)
        per-index (fn [lam-f lam-g]
                    (fn [k] (computed-equivalence (app lam-f (numeral k))
                                                  (app lam-g (numeral k)))))
        obj-eq  (mapsum-corresponds f-obj g-obj  (per-index f-obj g-obj)  column-count)
        dual-eq (mapsum-corresponds f-dual g-dual (per-index f-dual g-dual) row-count)
        scaled-bound (:value (bound-spec 'optimization/scaling-bridge-scaled scaled))
        premise (at-most-respects L-s checked-left R-s checked-right obj-eq dual-eq scaled-bound)
        transported
        (app (function/const* 'signed/lp-scaled-objectives-bound [zero-level])
             nat (numeral (dec D)) (numeral 0)
             c x b y cols rows premise)]
    {:name alias :universes []
     :type (sle (objective x) dual-objective)
     :value transported}))

(defn- dual-value [{:keys [capacities prices]}]
  (reduce +' 0 (map *' (map rationalize capacities) (map rationalize prices))))

(defn- audit-identity
  "A content-addressed identity for the whole check: the exact instance, the
  declarations that were checked, and their axiom closures. Two runs on the same
  data produce the same id, and any change to the data changes it."
  [instance verdicts]
  (canonical/content-id
   {:instance instance
    :declarations (into (sorted-map)
                        (map (fn [[name verdict]]
                               [(str name) (select-keys verdict [:id :status])]))
                        verdicts)}))

(defn- run-specs [checked-environment instance specs]
  (let [environment (support/extend-with checked-environment :lp-certificate specs)
        ids (support/spec-ids environment specs)
        verdicts
        (into (sorted-map)
              (map (fn [[name id]]
                     (let [declaration (environment/declaration environment id)]
                       [name {:id id
                              :status (:status
                                       (kernel/check
                                        environment
                                        (:rainbow/value declaration)
                                        (:rainbow/type declaration)
                                        (set (:rainbow/universes declaration))))
                              :axioms (kernel/axioms environment id)}])))
              ids)]
    {:verdicts verdicts :environment environment}))

(defn audit-bundle
  "The serializable record of a check, for someone who was not there.

  A hash alone is not provenance: it pins WHICH numbers were checked but says
  nothing about what was concluded or on what it rested. The bundle carries the
  exact instance, the verdict, every declaration id with its kernel status and
  axiom closure, and the environment the check ran against, so a reader can
  re-derive the identity and confirm the axiom closures are empty rather than
  take either on trust. It contains no proof terms and no live objects, so it
  can be written to disk and read back.

  result is what certify or bound returned; environment-id names the environment it was checked
  against. Returns result without :environment, with :audit/environment-id and
  :audit/schema-version added.

  Example:
    (lp/audit-bundle (lp/certify env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]})
                     \"sha256:environment-under-test\")
    ;; => {:status :certified :audit/environment-id \"sha256:environment-under-test\" :audit/schema-version 1 ...}"
  [result environment-id]
  (-> result
      (dissoc :environment)
      (assoc :audit/environment-id environment-id
             :audit/schema-version schema-version)))

(defn- construction-rejected
  "The refusal for an exception thrown while the certificate's declarations were built and
  checked. When it is milestone-support's add-spec refusal (data {:name :producer :result
  <the kernel's or the elaborator's refusal>}), :message is the refusal's own reason, taken at
  the level :kernel/category is taken from, not add-spec's generic \"Milestone declaration
  rejected\" (B-20261110-2: lp-view printed it after every kernel refusal; an LP certificate is
  not a milestone); otherwise it is the exception's message."
  [exception]
  (let [data (ex-data exception)
        result (:result data)
        ;; the useful category is usually the kernel's, nested inside the
        ;; declaration rejection; dropping it makes every refusal look alike
        inner (get-in result [:error :cause])
        [category reason] (if (some? (get-in inner [:error :error/category]))
                            [(get-in inner [:error :error/category]) (or (:message inner) (:message result))]
                            [(get-in result [:error :error/category]) (:message result)])]
    {:status :rejected
     :error/category (:error/category data :lp-certificate/construction-failed)
     :message (if (and (map? result) (= :rejected (:status result)) (not (string/blank? reason)))
                reason
                (.getMessage exception))
     :kernel/category category
     :data data}))

;; ---- refusing malformed data before anything else ---------------------------
;;
;; The lookup tables read the LAST entry for any index past the end, and the
;; statement only quantifies over the listed indices 0..n-1 and 0..m-1. So a
;; plan with an extra entry is certified about its first n entries while the
;; result, and anything written from it, names all of them; and a short vector
;; silently repeats its last entry (or throws from `preflight`). Neither is a
;; certificate of what was submitted. Every length and every entry is therefore
;; checked against the instance before any encoding, estimate or kernel work.

(def ^:private senses #{nil :maximize :minimize})

(defn- refusal [category field message & {:as details}]
  (merge {:status :rejected :error/category category :field field :message message}
         details))

(defn- entries-word [k] (if (= 1 k) "1 entry" (str k " entries")))

(defn- length-refusal
  "nil when `value` has `expected` entries, else a :lp-certificate/shape-mismatch
  naming the field, what it should hold, and what it holds. An absent field reads
  as empty, so it is refused exactly when entries are required."
  [instance field expected per]
  (let [value (get instance field)
        actual (count value)]
    (when-not (= expected actual)
      (refusal :lp-certificate/shape-mismatch field
               (str (pr-str field) " must have " (entries-word expected) " (" per "), but "
                    (if (nil? value) "it is missing" (str "it has " actual))
                    ". The certificate would otherwise be checked on a different vector than the one submitted.")
               :expected expected :actual (if (nil? value) :missing actual)))))

(defn- entry-refusal
  "nil when every value is an exact rational, else a :lp-certificate/not-rational
  naming the first entry that is not."
  [path values]
  (some (fn [[index value]]
          (when-not (rational? value)
            (let [at (conj path index)]
              (refusal :lp-certificate/not-rational (first path)
                       (str "Entry " (pr-str at) " is " (pr-str value)
                            "; every coefficient must be an exact rational (an integer or a ratio like 3/2"
                            (when (float? value) ", not a floating-point number") ").")
                       :entry at :actual value))))
        (map-indexed vector values)))

(defn shape-problem
  "nil when `instance` -- the instance merged with its certificate -- has the shape
  `certify` and `bound` check, otherwise the `:rejected` result to return.

  With m = (count :capacities) rows and n = (count :margins) columns: :matrix has m
  rows of n entries, :plan n entries, :prices m entries, each of :equalities is
  {:row <n entries> :value v} with one :equality-prices entry each, :sense is
  absent, :maximize or :minimize, every number is an exact rational, and there is no
  other key (B-20261104-1: a misspelt :sense or :equalities was ignored). The
  refusal names the field (:field), with :expected and :actual for a length, the
  offending :entry for a value, or the unknown :key and the :nearest known one.
  Costs no kernel work.

  The refusal is {:status :rejected :error/category <c> :field :message ...}, c one of
  :lp-certificate/shape-mismatch, :lp-certificate/not-rational, :lp-certificate/unknown-sense,
  :lp-certificate/empty-instance or :lp-certificate/unknown-key.

  Example:
    (lp/shape-problem {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0 7] :prices [0 2]})
    ;; => {:status :rejected :error/category :lp-certificate/shape-mismatch :field :plan :expected 2 :actual 3 ...}"
  [instance]
  (if-not (map? instance)
    (refusal :lp-certificate/shape-mismatch :instance
             (str "An LP instance is a map {:matrix :capacities :margins :plan :prices}, not "
                  (pr-str (type instance)) "."))
    (let [{:keys [matrix capacities margins sense equalities equality-prices]} instance
          ;; B-20261104-1: a misspelt key was ignored, changing the LP that was checked
          unknown (unknown-key-refusal instance)
          ;; B-20261116-2: counted only when sequential. (count 5) threw before the
          ;; vector check below could refuse a scalar :capacities or :margins; that
          ;; check runs before anything reads m or n.
          m (if (sequential? capacities) (count capacities) 0)
          n (if (sequential? margins) (count margins) 0)]
      (or
       unknown
       (non-vector-field-refusal instance)
       (when-not (contains? senses sense)
         (refusal :lp-certificate/unknown-sense :sense
                  (str ":sense must be :maximize or :minimize (or absent, meaning :maximize), not "
                       (pr-str sense) ".")
                  :actual sense))
       (when (zero? n)
         (if (nil? margins)
           (refusal :lp-certificate/shape-mismatch :margins
                    ":margins is missing; it gives the objective coefficient of each column, so it also fixes the number of columns."
                    :expected :at-least-one :actual :missing)
           (refusal :lp-certificate/empty-instance :margins
                    "An LP needs at least one column, but :margins is empty."
                    :expected :at-least-one :actual 0)))
       (when (and (zero? m) (empty? equalities))
         (if (and (nil? capacities) (seq matrix))
           (length-refusal instance :capacities (count matrix) "one per row of :matrix")
           (refusal :lp-certificate/empty-instance :capacities
                    "An LP needs at least one row, but :capacities is empty or missing and there are no :equalities."
                    :expected :at-least-one :actual (if (nil? capacities) :missing 0))))
       (length-refusal instance :matrix m "one row per entry of :capacities")
       (some (fn [[i row]]
               (cond (not (sequential? row))
                     (refusal :lp-certificate/shape-mismatch :matrix
                              (str "Row " i " of :matrix must be a vector, not " (pr-str row) ".")
                              :entry [:matrix i] :actual row)
                     (not= n (count row))
                     (refusal :lp-certificate/shape-mismatch :matrix
                              (str "Row " i " of :matrix must have " (entries-word n)
                                   " (one per entry of :margins), but it has " (count row) ".")
                              :entry [:matrix i] :expected n :actual (count row))))
             (map-indexed vector matrix))
       (length-refusal instance :plan n "one per column, as :margins")
       (length-refusal instance :prices m "one per row, as :capacities")
       (some (fn [[k equality]]
               (cond (not (and (map? equality) (sequential? (:row equality)) (contains? equality :value)))
                     (refusal :lp-certificate/shape-mismatch :equalities
                              (str "Equality " k " must be {:row [..] :value v}, not " (pr-str equality) ".")
                              :entry [:equalities k] :actual equality)
                     (not= n (count (:row equality)))
                     (refusal :lp-certificate/shape-mismatch :equalities
                              (str "The :row of equality " k " must have " (entries-word n)
                                   " (one per entry of :margins), but it has " (count (:row equality)) ".")
                              :entry [:equalities k :row] :expected n :actual (count (:row equality)))))
             (map-indexed vector equalities))
       (length-refusal instance :equality-prices (count equalities) "one free price per equality")
       (some (fn [[i row]] (entry-refusal [:matrix i] row)) (map-indexed vector matrix))
       (some (fn [field] (entry-refusal [field] (get instance field)))
             [:capacities :margins :plan :prices :equality-prices])
       (some (fn [[k {:keys [row value]}]]
               (or (entry-refusal [:equalities k :row] row)
                   (when-not (rational? value)
                     (refusal :lp-certificate/not-rational :equalities
                              (str "The :value of equality " k " is " (pr-str value)
                                   "; every coefficient must be an exact rational (an integer or a ratio like 3/2).")
                              :entry [:equalities k :value] :actual value))))
             (map-indexed vector equalities))))))

(defn bound
  "Kernel-checks that no feasible plan scores above `capacities . prices`.

  Unlike `certify` this does NOT require the gap to be closed, so it applies to a
  plan from a truncated or heuristic solve. The reported `:gap` is the distance
  from the achieved value to the proved bound -- the quality guarantee a buyer
  can act on.

  checked-environment must hold the LP duality and signed-order modules; instance is as for
  certify. Options: :alias (default optimization/lp-instance-bound; <alias>-universal is checked
  too), :reductions (default kernel/*reduction-budget*), :preflight? (default true) and
  :integerize? (default false: check the instance scaled to integers, report in its own units).
  Returns {:status :bounded ...} or {:status :rejected ...} with :instance :sense :rows :columns
  :reductions :integer-scale :instance/checked :declarations :audit/id :achieved :bound
  :direction (:upper, or :lower for :minimize) :gap; a refusal before the kernel is the
  shape-problem map, an :lp-certificate/predicted-over-budget map, or, when construction throws,
  {:status :rejected :error/category :message :kernel/category :data}.

  Example:
    (lp/bound env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [2 0] :prices [0 2]}
              {:alias 'optimization/truncated-bound})
    ;; => {:status :bounded :achieved 4 :bound 6 :gap 2 :direction :upper ...}"
  ([checked-environment instance] (bound checked-environment instance nil))
  ([checked-environment instance
    {:keys [alias reductions preflight? integerize?]
     :or {alias 'optimization/lp-instance-bound
          reductions kernel/*reduction-budget*
          preflight? true
          integerize? false}}]
   ;; before integerize or preflight read any entry: see shape-problem
   (if-let [refusal (shape-problem instance)]
     refusal
   (try
     (binding [kernel/*reduction-budget* reductions]
     ;; When asked to integerize, the KERNEL CHECKS THE SCALED INSTANCE -- a
     ;; genuinely different proof about genuinely different data -- while the
     ;; numbers reported back are computed from the ORIGINAL, so the caller reads
     ;; a bound in their own units rather than in units of D^3.
       (let [[checked scale] (if integerize? (integerize instance) [instance 1])]
         (if-let [refusal (predicted-refusal checked reductions preflight?)]
       ;; predicted-refusal reports the scale OF THE INSTANCE IT SAW, which is
       ;; the actionable number; the outer scale would overwrite it with 1
           refusal
           (let [standard (standard-form checked)
                 original (standard-form instance)
                 specs [(bound-spec alias standard)
                        (universal-bound-spec
                         (symbol (namespace alias) (str (name alias) "-universal"))
                         standard)]
                 {:keys [verdicts]} (run-specs checked-environment standard specs)
                 numbers (reported instance
                                   (objective-value original)
                                   (dual-value original))]
             (merge
              {:status (if (every? #(= :checked (:status %)) (vals verdicts))
                         :bounded :rejected)
               :instance instance
               :sense (if (minimizing? instance) :minimize :maximize)
               :rows (count (:capacities instance))
               :columns (count (:margins instance))
               :reductions reductions
         ;; the audit chain: what was checked, and what it was derived from.
         ;; The id necessarily identifies the SCALED check when scaling happened
         ;; -- that is what the kernel actually accepted -- so the scale and the
         ;; checked instance are recorded beside it rather than hidden.
               :integer-scale scale
               :instance/checked checked
               :declarations verdicts
               :audit/id (audit-identity checked verdicts)}
              numbers)))))
     (catch clojure.lang.ExceptionInfo exception
       (construction-rejected exception))))))

(defn certify
  "Kernel-checks that `plan` is optimal for the instance, with `prices` as the
  dual certificate.

  The instance is `{:matrix [[..]] :capacities [..] :margins [..] :plan [..]
  :prices [..]}` over any Clojure rationals, negative included, for the program
  `maximize margins . plan subject to matrix * plan <= capacities, plan >= 0`.
  Data of the wrong shape -- a plan or price vector of the wrong length, a ragged
  matrix, an entry that is not an exact rational -- is refused before any other
  work (see `shape-problem`).

  checked-environment must hold the LP duality and signed-order modules. Options: :alias
  (default optimization/lp-instance-optimal; <alias>-value is checked too), :reductions (default
  kernel/*reduction-budget*), :preflight? (default true), :proof (:reflection, or the default
  composed proof) and :table (:linear, the default, or :binary lookups). Returns {:status
  :certified ...} or {:status :rejected ...} with :instance :sense :objective :rows :columns
  :reductions :declarations (name -> {:id :status :axioms}) :audit/id :proof :bundle/modules
  :environment; a refusal before the kernel is the shape-problem map, an
  :lp-certificate/predicted-over-budget map, or, when construction throws, {:status :rejected
  :error/category :message :kernel/category :data}.

  Example:
    (lp/certify env {:matrix [[1 1] [1 0]] :capacities [4 3] :margins [2 -1] :plan [3 0] :prices [0 2]})
    ;; => {:status :certified :objective 6 :sense :maximize :rows 2 :columns 2 ...}"
  ([checked-environment instance] (certify checked-environment instance nil))
  ([checked-environment instance
    {:keys [alias reductions preflight? proof table]
     :or {alias 'optimization/lp-instance-optimal
          reductions kernel/*reduction-budget*
          preflight? true}}]
   ;; a plan or price vector of the wrong length is not a certificate of what was submitted
   (if-let [refusal (shape-problem instance)]
     refusal
   (try
     (binding [kernel/*reduction-budget* reductions
               *table-encoding* (or table :linear)]
       (if-let [refusal (predicted-refusal instance reductions preflight?)]
         refusal
         (let [standard (standard-form instance)
               ;; a reflective certificate needs the checker and its soundness theorem
               checked-environment (if (= :reflection proof)
                                     (module/install-module checked-environment
                                                            'rainbow.math.rational.signed.lp-certificate-reflect)
                                     checked-environment)
               specs [(certificate-spec alias standard {:proof proof})
                      (value-spec (symbol (namespace alias)
                                          (str (name alias) "-value"))
                                  standard)]
               {:keys [verdicts environment]}
               (run-specs checked-environment standard specs)]
           {:status (if (every? #(= :checked (:status %)) (vals verdicts))
                      :certified :rejected)
            :instance instance
            :sense (if (minimizing? instance) :minimize :maximize)
            :objective (:achieved (reported instance (objective-value standard)
                                            (dual-value standard)))
            :rows (count (:capacities instance))
            :columns (count (:margins instance))
            :reductions reductions
            :declarations verdicts
            :audit/id (audit-identity instance verdicts)
            :proof (or proof :composed)
            ;; the modules a bundle of this certificate must install on its base
            :bundle/modules (cond-> '[rainbow.math.rational.signed.lp-duality-on rainbow.math.rational.signed.decide-order]
                              (= :reflection proof) (conj 'rainbow.math.rational.signed.lp-certificate-reflect))
            :environment environment})))
     (catch clojure.lang.ExceptionInfo exception
       (construction-rejected exception))))))

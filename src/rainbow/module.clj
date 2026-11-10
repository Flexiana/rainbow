(ns rainbow.module
  "Declarative module dependencies.

  A proof module names the modules it depends on in `deps` (a vector of namespace
  symbols) and adds only its own declarations in `install` (environment ->
  environment). `install-module` installs a module together with everything it
  depends on, each module exactly once and in dependency order: every module after
  all of its dependencies, siblings in the order they are listed.

  The environment remembers which modules it has installed under ::installed. That
  key is bookkeeping only: an environment's identity is computed from its
  declarations, so it is unaffected. Re-installing a module that an environment
  already has is a no-op, which is what makes a dependency shared by many modules
  cost one install instead of one per path to it.

  The kernel still checks every declaration, once. Nothing here is trusted: a
  missing dependency shows up as the first spec that names one of its constants
  failing to elaborate (:elaborate/unknown-constant), before the kernel sees it,
  unless another dependency happens to install that module."
  (:require [rainbow.environment :as environment]))

(defn- module-var [ns-sym var-sym]
  (require ns-sym)
  (ns-resolve ns-sym var-sym))

(defn deps
  "The modules ns-sym declares it depends on: requires the namespace ns-sym (a symbol) and returns
  its `deps` var as a vector of namespace symbols, or [] when it defines no `deps`. Throws when the
  namespace cannot be loaded.

  Example:
    (module/deps 'my.proofs)   ; my.proofs holds (def deps '[my.base my.lemmas])
    ;; => [my.base my.lemmas]"
  [ns-sym]
  (vec (some-> (module-var ns-sym 'deps) deref)))

(defn order
  "Every module reachable from roots, each once, each after all of its dependencies.
  Throws on a dependency cycle, naming it.

  roots is a sequence of namespace symbols; dependencies are read with `deps`. Returns a vector of
  namespace symbols, roots and siblings in the order listed. A cycle throws ex-info with message
  \"module dependency cycle\" and data {:module m :path modules-being-visited}.

  Example:
    (module/order ['root])   ; root deps [left right], left and right deps [shared]
    ;; => [shared left right root]"
  [roots]
  (loop [stack (mapv (fn [r] [r false]) (rseq (vec roots)))
         visiting #{}
         done #{}
         out []]
    (if-let [[n expanded?] (peek stack)]
      (let [stack (pop stack)]
        (cond
          (done n) (recur stack visiting done out)
          expanded? (recur stack (disj visiting n) (conj done n) (conj out n))
          (visiting n) (throw (ex-info "module dependency cycle" {:module n :path visiting}))
          :else (recur (into (conj stack [n true])
                             (map (fn [d] [d false]) (rseq (deps n))))
                       (conj visiting n) done out)))
      out)))

(defn installed
  "The modules an environment has installed through this namespace.

  Returns the set of namespace symbols recorded under :rainbow.module/installed by
  `install-module`, or #{} when there are none.

  Example:
    (module/installed (environment/empty-environment))
    ;; => #{}"
  [environment]
  (::installed environment #{}))

(defn install-module
  "Installs ns-sym and its dependencies into environment, skipping modules the
  environment already has.

  Walks `order` of [ns-sym] and calls each module's `install` (or, for a module without one, its
  `extend-environment`) on the environment so far. Returns the resulting environment with every
  installed module added to :rainbow.module/installed. Throws ex-info when a module has neither
  function, when an installer returns something other than a declaration environment
  (:error/category :module/invalid-environment), and passes on whatever an installer throws.

  Example:
    (module/installed (module/install-module (environment/empty-environment) 'root))
    ;; => #{shared left right root}   ; root deps [left right], left and right deps [shared]"
  [environment ns-sym]
  (reduce (fn [env n]
            (if (contains? (installed env) n)
              env
              ;; A module not yet converted to declared dependencies has no install: its
              ;; extend-environment installs its own dependencies, as before.
              (let [install (or (module-var n 'install) (module-var n 'extend-environment))]
                (when-not install
                  (throw (ex-info "module has neither install nor extend-environment" {:module n})))
                (let [result (install env)]
                  (when-not (and (map? result)
                                 (= environment/schema-version (:rainbow.environment/schema-version result))
                                 (map? (:rainbow.environment/declarations result))
                                 (map? (:rainbow.environment/aliases result))
                                 (vector? (:rainbow.environment/order result)))
                    (throw (ex-info "module installer did not return a declaration environment"
                                    {:error/category :module/invalid-environment :module n})))
                  (update result ::installed (fnil conj #{}) n)))))
          environment
          (order [ns-sym])))

(ns rainbow.fixtures.verify-refusals
  "A proof module whose theorem specs a test chooses by binding *specs* (rainbow.verify-messages-test):
  a theorem the kernel refuses, a proof that does not elaborate, or no theorems at all. *declarations*
  adds the module's own declarations before the specs (identity by default: the test's base holds them)."
  (:require [rainbow.math.milestone-support :as support]))

(def ^:dynamic *specs* [])

(def ^:dynamic *declarations* identity)

(defn extend-environment [env] (support/extend-with (*declarations* env) :verify-refusals-fixture *specs*))

(defn theorem-ids [env] (support/spec-ids env *specs*))

(ns rainbow.fixtures.verify-refusals
  "A proof module whose theorem specs a test chooses by binding *specs* (rainbow.verify-messages-test):
  a theorem the kernel refuses, a proof that does not elaborate, or no theorems at all."
  (:require [rainbow.math.milestone-support :as support]))

(def ^:dynamic *specs* [])

(defn extend-environment [env] (support/extend-with env :verify-refusals-fixture *specs*))

(defn theorem-ids [env] (support/spec-ids env *specs*))

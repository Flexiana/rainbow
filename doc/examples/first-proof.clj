;; Your first proof: the forms of doc/first-proof.md, in order. Run them from the repository root,
;;     lein run -m clojure.main doc/examples/first-proof.clj
;; or type them into `lein repl` one at a time (leave out the last one, (shutdown-agents)).

(require '[rainbow.checkpoint :as checkpoint]
         '[rainbow.elaborate :as elaborate]
         '[rainbow.kernel :as kernel]
         '[rainbow.main :as main]
         '[rainbow.repl :as repl]
         '[rainbow.tactic :as tactic]
         '[rainbow.term :as term])

(def loaded (checkpoint/load-checkpoint main/default-checkpoint))
(def env (:environment loaded))
(println "base:" (:status loaded))

(defn kernel-term [surface]
  (let [elaborated (elaborate/core-expression env surface)]
    (assert (= :elaborated (:status elaborated)) (pr-str elaborated))
    (:term elaborated)))

;; for all propositions A and B: from A, and from A -> B, conclude B
(def modus-ponens (kernel-term '[:forall [[A Prop] [B Prop]] [:-> A [:-> A B] B]]))

(def found (repl/search! (repl/proof-state (repl/goal env modus-ponens)) {:wall-ms 10000}))
(println "search:" (:status found) "kernel:" (get-in found [:kernel :status]))
(println "steps:" (mapv :event/tactic (get-in found [:proof :proof/history])))

(def s0 (repl/proof-state (repl/goal env modus-ponens)))
(def s1 (:state (repl/try! s0 (tactic/intro 'A))))
(def s2 (:state (repl/try! s1 (tactic/intro 'B))))
(def s3 (:state (repl/try! s2 (tactic/intro 'a))))
(def s4 (:state (repl/try! s3 (tactic/intro 'f))))
(println "context:" (mapv :goal/name (repl/context s4)))

(def wrong (repl/try! s4 (tactic/intro 'x)))
(println "intro on B:" (:status wrong) (:failure/category (repl/why wrong)))

(def s5 (:state (repl/try! s4 (tactic/apply [:bound 0]))))
(def by-hand (repl/try! s5 (tactic/assumption)))
(println "by hand:" (:status by-hand) "kernel:" (get-in by-hand [:kernel :status]))

(def unprovable (kernel-term '[:forall [[A Prop] [B Prop]] [:-> A B]]))
(def blocked (repl/search! (repl/proof-state (repl/goal env unprovable)) {:wall-ms 10000}))
(println "search:" (:status blocked) (:reason blocked) "open goals:" (count (:remaining blocked)))
(println "failures:" (mapv :class (:dominant-failures blocked)))

(def nat '[:const data/Nat []])
(defn plus [a b] [:app '[:const algebra/nat-add []] a b])
(defn equal [a b] [:app '[:const equality/Eq [[:succ [:zero]]]] nat a b])

(def two-plus-three (kernel-term (equal (plus [:nat 2] [:nat 3]) [:nat 5])))
(def computed (repl/try! (repl/proof-state (repl/goal env two-plus-three)) (tactic/reflexivity)))
(println "2 + 3 = 5:" (:status computed) "kernel:" (get-in computed [:kernel :status]))

(def add-zero (kernel-term [:forall [['n nat]] (equal (plus 'n '[:const data/zero []]) 'n)]))
(def n-introduced (:state (repl/try! (repl/proof-state (repl/goal env add-zero)) (tactic/intro 'n))))
(def by-lemma (repl/try! n-introduced (tactic/apply (kernel-term '[:const algebra/nat-add-zero-right []]))))
(println "n + 0 = n:" (:status by-lemma) "kernel:" (get-in by-lemma [:kernel :status]))

(defn theorem [alias result]
  (let [{proof-type :proof/type proof-term :proof/term} (:proof result)]
    {:rainbow/kind :theorem
     :rainbow/aliases #{alias}
     :rainbow/universes []
     :rainbow/type proof-type
     :rainbow/value proof-term
     :rainbow/transparency :opaque
     :rainbow/dependencies (into (term/constants proof-type) (term/constants proof-term))
     :rainbow/provenance {:origin :native :producer :repl}
     :rainbow/schema-version 1}))

(defn add-theorem [environment alias result]
  (let [added (kernel/add-declaration environment (theorem alias result))]
    (assert (= :accepted (:status added)) (pr-str (dissoc added :environment)))
    (:environment added)))

(def mine (-> env
              (add-theorem 'my/modus-ponens found)
              (add-theorem 'my/add-zero-right by-lemma)))

(def bundle (main/proof-bundle {:checkpoint main/default-checkpoint
                                :modules []
                                :base-env env
                                :env mine
                                :claims '[my/modus-ponens my/add-zero-right]
                                :meta {:made-by "doc/first-proof.md"}}))
(main/write-bundle! "my-first-proof.edn" bundle)
(println "wrote my-first-proof.edn:" (count (:declarations bundle)) "declarations," (count (:claims bundle)) "claims")

(shutdown-agents)

import KiwiLean.R412.SearchTerminalCarrierBooks
import KiwiLean.R412.SearchTerminalCarrierTests
import KiwiLean.R412.GuardMenu
/-! Full Bins semantics for the four *emitted* ordinal dictionaries.
This includes the original finite threshold using the actual cardinality
of every form-level pair (not merely the number of unexpanded panels). -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.FinBook
open Perturbation.Exact Bump.Exact
variable {X I E J L:Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [DecidableEq I] [Fintype J] [DecidableEq J] {M N m:ℕ} {n:E→ℕ}
  (xs:FinBook X) (ls:FinBook I) (es:FinBook E) (tests:FinBook J)
  (Z:Menu X I E J) (B:Tables X I L E N m n) (aux:Finset X) (s:Report X E M m) (l:ℕ)
def exactBins := Carrier.tests tests.equiv.symm (Carrier.bins xs.equiv.symm es.equiv.symm (Z.bins B aux s l))
set_option quotPrecheck false
local notation "Q" => exactBins xs es tests Z B aux s l
omit [DecidableEq I] in
theorem exactBins_rows (i:tests.Id) (x:xs.Id):
    (Q).names i=rename xs es (Z.names (tests.equiv i)) ∧ (Q).width i=Z.width (tests.equiv i) ∧
    (Q).S=Carrier.sig xs.equiv.symm es.equiv.symm s.S ∧ (Q).d=Carrier.metric xs.equiv.symm s.d ∧
      (x∈(Q).aux↔xs.equiv x∈aux) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  change x∈aux.map xs.equiv.symm.toEmbedding↔_
  simp
theorem exactBins_weight (i:tests.Id) (x:xs.Id):
    (Q).w i x=weight (weights xs ls B.labels) (xs.equiv.symm∘Z.label∘ls.equiv) (Q).d ((Q).width i) x := by
  have P:=Carrier.weight_map xs.equiv.symm ls.equiv.symm B.labels Z.label s.d
    (Z.width (tests.equiv i)) (xs.equiv x)
  rw [Equiv.symm_apply_apply] at P
  exact P.symm
omit [DecidableEq I] in
theorem exactBins_constants :
    (Q).C=100*B.b^2*(1+ampScale Z.Δ M) ∧ (Q).B=density M N es.data.length B.b Z.Δ*B.K ∧
    (Q).limit=limit M N es.data.length l tests.data.length xs.data.length Z.extras B.b Z.Δ B.K := by
  have E:Fintype.card E=es.data.length:=(Fintype.card_congr es.equiv.symm).trans (Fintype.card_fin _)
  have J:Fintype.card J=tests.data.length:=(Fintype.card_congr tests.equiv.symm).trans (Fintype.card_fin _)
  have X:Fintype.card X=xs.data.length:=(Fintype.card_congr xs.equiv.symm).trans (Fintype.card_fin _)
  exact ⟨rfl,by change density _ _ (Fintype.card _) _ _*_= _;rw [E],
    by change limit _ _ (Fintype.card _) _ (Fintype.card _) (Fintype.card _) _ _ _ _=_;rw [E,J,X]⟩
#print axioms exactBins_rows
#print axioms exactBins_weight
#print axioms exactBins_constants
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.FinBook

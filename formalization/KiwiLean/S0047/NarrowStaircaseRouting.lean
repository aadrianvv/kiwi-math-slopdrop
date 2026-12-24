import KiwiLean.S0047.NarrowGatedColumns
import KiwiLean.S0047.NarrowDemandRank

/-! Section 3 of the split staircase atlas, on actual coloured columns:
its two ranges of numerical inequalities are sufficient without a
separate LR-tableau, marking, flow, or divisibility hypothesis. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped Classical BigOperators

theorem staircase_routing {J:Type*} [Fintype J] [DecidableEq J] {m j k:ℕ} (jj:2≤j)
    (z:J→ℕ)
    (balance:(∑i:Fin j,(m-i.val))+(∑i:Fin k,(m-(j+i.val)))=∑c,z c)
    (short:∀t:ℕ,0<t→t<j-1→demandPrefix m t≤∑c:J,min (z c) t)
    (large:∀t:ℕ,j-1≤t→t≤j+k-1→demandPrefix m (t+1)≤∑c:J,min (z c) t):
    ∃P:J→Finset (Fin j),∃Q:J→Finset (Fin k),
      (∀i:Fin j,(univ.filter (fun c=>i∈P c)).card=m-i.val) ∧
      (∀i:Fin k,(univ.filter (fun c=>i∈Q c)).card=m-(j+i.val)) ∧
      (∀c,(P c).card≤j-1) ∧ (∀c,(P c).card+(Q c).card=z c):=by
  apply fill_gates (fun i:Fin j=>m-i.val) (fun i:Fin k=>m-(j+i.val)) z (fun _=>j-1) balance
  intro P Q
  have p:P.card≤j:=by simpa using P.card_le_univ
  have q:Q.card≤k:=by simpa using Q.card_le_univ
  let t:=min (j-1) P.card+Q.card
  change _≤∑c:J,min (z c) t
  refine (split_subset_demand m P Q).trans ?_
  by_cases zero:t=0
  · have z0:P.card+Q.card=0:=by dsimp [t] at zero;omega
    simp [z0,demandPrefix,zero]
  · by_cases s:t<j-1
    · have eq:P.card+Q.card=t:=by dsimp [t] at s ⊢;omega
      rw [eq];exact short t (Nat.pos_of_ne_zero zero) s
    · have upper:t≤j+k-1:=by dsimp [t];omega
      have one:P.card+Q.card≤t+1:=by dsimp [t];omega
      exact (demandPrefix_mono m one).trans (large t (Nat.le_of_not_gt s) upper)
#print axioms staircase_routing
end
end KiwiLean.S0047.NarrowGate

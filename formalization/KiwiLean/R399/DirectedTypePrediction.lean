import KiwiLean.R399.OpenTypePrediction
import KiwiLean.R399.RowBudget

/-! R399 §6: damped sets produce an actual prediction on pairs of
the new first-type labels, with the old higher-type error budget. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V F : Type*} [Fintype V] [DecidableEq F]

theorem exists_directed_type_prediction (row : V → V → Prop)
    (symm : ∀ ⦃u v⦄, row u v → row v u) (S : Finset V)
    (P : V → F) {k H : ℕ} (d : Damped row P S k H) :
    ∃ prediction : (V ⊕ Finset V) → (V ⊕ Finset V) → Bool,
      ∀ u, (hitDiscrepancy (fun x y => decide (row x y)) P (labels P)
        (prediction (openType row S u) ∘ openType row S) u).card ≤ 10*k^2 + 4*H := by
  classical
  let Q := openType row S
  let realized (b : V ⊕ Finset V) := ∃ x, Q x = b
  let rep (b : V ⊕ Finset V) (hb : realized b) : V := Classical.choose hb
  have rep_spec (b) (hb : realized b) : Q (rep b hb) = b := Classical.choose_spec hb
  let src (b : V ⊕ Finset V) (hb : realized b) : V :=
    Classical.choose (firstType_source_prediction d (rep b hb))
  have src_works (b) (hb : realized b) :=
    Classical.choose_spec (firstType_source_prediction d (rep b hb))
  let p (z t : V ⊕ Finset V) : Bool :=
    if hz : realized z then
      if ht : realized t then decide (row (src z hz) (rep t ht)) else false
    else false
  refine ⟨p,?_⟩
  intro u
  have hu : realized (Q u) := ⟨u,rfl⟩
  let s := src (Q u) hu
  obtain ⟨hs,hclose⟩ := src_works (Q u) hu
  have hpred (v : V) : p (Q u) (Q v) = decide (row s v) := by
    have hv : realized (Q v) := ⟨v,rfl⟩
    dsimp only [p]
    rw [dite_eq_left hu,dite_eq_left hv]
    have e : row s (rep (Q v) hv) = row s v :=
      selected_row_constant symm hs (rep_spec (Q v) hv)
    simp only [s,decide_eq_decide]
    exact Iff.of_eq e
  have sub : (hitDiscrepancy (fun x y => decide (row x y)) P (labels P)
        (p (Q u) ∘ Q) u) ⊆ touched row P u s := by
    intro b hb
    simp only [hitDiscrepancy,mem_filter] at hb
    obtain ⟨-, y, hy, hv⟩ := hb
    apply (mem_touched row).mpr
    refine ⟨y,hy,?_⟩
    intro he
    exact hv (by simp only [Function.comp_apply,hpred,decide_eq_decide]; exact Iff.of_eq he)
  exact (card_le_card sub).trans (hclose u (rep_spec (Q u) hu))

#print axioms exists_directed_type_prediction

end KiwiLean.R399

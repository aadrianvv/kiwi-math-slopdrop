import KiwiLean.R399.SymmetricPrediction
import KiwiLean.R399.Representatives

/-! R399 §6: instantiate the majority charge with one actual representative
from each fine block. The majority predictions on coarse blocks give the
post-adjustment discrepancy budget for every vertex, not just for
representatives. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V F Q : Type*} [Fintype V] [LinearOrder V] [DecidableEq F]

theorem exists_symmetric_type_prediction (row : V → V → Prop)
    (symm : ∀ u v, row u v = row v u) (P : V → F) (Qlabel : V → Q)
    (refines : ∀ u v, P u = P v → Qlabel u = Qlabel v) (old : Q → Q → Bool) (M : ℕ)
    (budget : ∀ u, (hitDiscrepancy (fun x y => decide (row x y)) P (labels P)
      (old (Qlabel u) ∘ Qlabel) u).card ≤ M) :
    ∃ prediction : Q → Q → Bool, (∀ a b, prediction a b = prediction b a) ∧
      ∀ u, (hitDiscrepancy (fun x y => decide (row x y)) P (labels P)
        (prediction (Qlabel u) ∘ Qlabel) u).card ≤ 3*M := by
  classical
  let T := reps P
  let E (p : Q) := T.filter fun v => Qlabel v = p
  let score (p q : Q) : ℕ := ∑ x ∈ E p, ∑ y ∈ E q, (if row x y then 1 else 0 : ℕ)
  let new := symmetricPrediction old score (fun p => (E p).card)
  have ss (p q : Q) : score p q = score q p := by
    unfold score
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by rw [symm y x]))
  refine ⟨new,symmetricPrediction_symm old score _ ss,?_⟩
  intro u
  let p := Qlabel u
  let changed := (T.image Qlabel).filter fun q => old p q ≠ new p q
  let bad (x y : V) := decide (row x y) ≠ old p (Qlabel y)
  let U := (T.filter fun y => Qlabel y ∈ changed).image P
  have Epos : (E p).Nonempty := by
    obtain ⟨w,hw,he⟩ := exists_rep P u
    exact ⟨w,mem_filter.mpr ⟨hw,refines w u he⟩⟩
  have inj : Set.InjOn P (T : Set V) := fun x hx y hy e =>
    le_antisymm (mem_reps.mp hx y e.symm) (mem_reps.mp hy x e)
  have aud (x : V) (hx : x ∈ E p) : (T.filter (bad x)).card ≤ M := by
    have H := budget x
    have hxp := (mem_filter.mp hx).2
    rw [hxp] at H
    have subset : (T.filter (bad x)).image P ⊆
        hitDiscrepancy (fun x y => decide (row x y)) P (labels P) (old p ∘ Qlabel) x := by
      intro c hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      have hy' := (mem_filter.mp hy).2
      simp only [hitDiscrepancy,mem_filter]
      exact ⟨mem_labels.mpr ⟨y,rfl⟩,y,rfl,hy'⟩
    rw [← card_image_of_injOn (inj.mono (by intro y hy; exact (mem_filter.mp hy).1))]
    exact (card_le_card subset).trans H
  have maj (q : Q) (hq : q ∈ changed) :
      (E p).card * (T.filter (fun y => Qlabel y = q)).card ≤
        2 * ∑ x ∈ E p, (T.filter (fun y => Qlabel y = q ∧ bad x y)).card := by
    change (E p).card * (E q).card ≤ _
    have charge := symmetricPrediction_charge old score (fun p => (E p).card) p q (mem_filter.mp hq).2
    have reindex (x : V) :
        (T.filter (fun y => Qlabel y = q ∧ bad x y)).card =
          ((E q).filter fun y => decide (row x y) ≠ old p q).card := by
      congr 1
      ext y
      simp only [mem_filter,E,bad]
      aesop
    simp_rw [reindex]
    have se : score p q ≤ (E p).card * (E q).card := by
      calc
        _ ≤ ∑ _x ∈ E p, ∑ _y ∈ E q, 1 := by
          apply sum_le_sum; intro x _
          apply sum_le_sum; intro y _
          split <;> omega
        _ = _ := by simp [Nat.mul_comm]
    cases h : old p q with
    | false =>
      simpa [score,h] using charge
    | true =>
      simp only [h, ite_true] at charge
      have comp : (∑ x ∈ E p, ((E q).filter fun y => decide (row x y) ≠ true).card) +
          score p q = (E p).card * (E q).card := by
        unfold score
        rw [← sum_add_distrib]
        calc
          _ = ∑ _x ∈ E p, ∑ _y ∈ E q, 1 := by
            apply sum_congr rfl
            intro x _
            have hb : (∑ y ∈ E q, (if decide (row x y) ≠ true then 1 else 0 : ℕ)) =
                ((E q).filter fun y => decide (row x y) ≠ true).card := sum_boole _ _
            rw [← hb,← sum_add_distrib]
            apply sum_congr rfl
            intro y _
            by_cases h : row x y <;> simp [h]
          _ = _ := by simp [Nat.mul_comm]
      omega
  have cost : U.card ≤ 2*M := by
    refine card_image_le.trans (majority_changed_count (E p) Epos T Qlabel changed bad M ?_ ?_)
    · intro x hx
      convert aud x hx using 1
      congr 1
      apply filter_congr_decidable
    · intro q hq
      convert maj q hq using 2
      congr 1
      funext i
      congr 1
      apply filter_congr_decidable
  have hit (y : V) (_ : P y ∈ labels P) (h : old p (Qlabel y) ≠ new p (Qlabel y)) :
      P y ∈ U := by
    obtain ⟨v,hv,he⟩ := exists_rep P y
    have hvq := refines v y he
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv,mem_filter.mpr
      ⟨mem_image.mpr ⟨v,hv,rfl⟩,hvq.symm ▸ h⟩⟩,he⟩
  exact discrepancy_after_adjustment (fun x y => decide (row x y)) P (labels P) U
    (old p ∘ Qlabel) (new p ∘ Qlabel) u M (budget u) cost hit

#print axioms exists_symmetric_type_prediction

end KiwiLean.R399

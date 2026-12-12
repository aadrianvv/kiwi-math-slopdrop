import KiwiLean.P3aRepresentations
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
namespace KiwiLean.P3a
open scoped BigOperators
open Finset

noncomputable def weightedSetSeries (A : Set ℕ) (k : ℕ) : PowerSeries ℕ := by
  classical
  exact PowerSeries.mk (fun n=>if ∃ a∈A,k*a=n then 1 else 0)

noncomputable def allowedWeightTuples {ι : Type*} [Fintype ι] (w : ι→ℕ)
    (A : Set ℕ) (n : ℕ) : Finset (ι→₀ℕ) := by
  classical
  exact (Finset.finsuppAntidiag Finset.univ n).filter
    (fun l=>∀ i,∃ a∈A,w i*a=l i)

noncomputable def weightedRepEquivAllowed {ι : Type*} [Fintype ι] {w : ι→ℕ}
    (hw : ∀ i,0<w i) (A : Set ℕ) (n : ℕ) :
    Rep w A n ≃ (allowedWeightTuples w A n) := by
  classical
  let T := allowedWeightTuples w A n
  let e (x : Rep w A n) : T := by
    let l := Finsupp.equivFunOnFinite.symm (fun i=>w i*x.val i)
    refine ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_,Finset.subset_univ _⟩,?_⟩⟩
    · simpa [l] using x.property.2
    · intro i
      exact ⟨x.val i,x.property.1 i,by simp [l]⟩
  have E (l : T) (i : ι) : ∃ a∈A,w i*a=l.val i :=
    (Finset.mem_filter.mp l.property).2 i
  let u (l : T) (i : ι) : ℕ := Classical.choose (E l i)
  have ua (l : T) (i : ι) : u l i∈A := (Classical.choose_spec (E l i)).1
  have ue (l : T) (i : ι) : w i*u l i=l.val i := (Classical.choose_spec (E l i)).2
  let f (l : T) : Rep w A n := by
    refine ⟨u l,ua l,?_⟩
    simpa only [ue] using (Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp l.property).1).1
  refine ⟨e,f,fun x=>?_,fun l=>?_⟩
  · apply Subtype.ext
    funext i
    change u (e x) i=x.val i
    have H := ue (e x) i
    change w i*u (e x) i=(Finsupp.equivFunOnFinite.symm (fun j=>w j*x.val j)) i at H
    exact Nat.eq_of_mul_eq_mul_left (hw i) (by simpa using H)
  · apply Subtype.ext
    ext i
    change (Finsupp.equivFunOnFinite.symm (fun j=>w j*u l j)) i=l.val i
    simpa using ue l i

theorem weighted_series_coeff_eq_repCount {ι : Type*} [Fintype ι] {w : ι→ℕ}
    (hw : ∀ i,0<w i) (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (∏ i, weightedSetSeries A (w i))=repCount w A n := by
  classical
  rw [repCount,Nat.card_congr (weightedRepEquivAllowed hw A n),Nat.card_eq_fintype_card,
    Fintype.card_coe,PowerSeries.coeff_prod]
  unfold allowedWeightTuples
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  simp only [weightedSetSeries,PowerSeries.coeff_mk]
  by_cases h : ∀ i, ∃ a∈A,w i*a=l i
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have H : ¬∀ j,∃ a∈A,w j*a=l j := fun z=>hi (z i)
    rw [ite_eq_right H]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

#print axioms weighted_series_coeff_eq_repCount
end KiwiLean.P3a

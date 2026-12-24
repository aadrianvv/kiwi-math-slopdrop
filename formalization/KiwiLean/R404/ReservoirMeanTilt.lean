import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact matching of the normalized mean with one reservoir unchanged

These are arithmetic statements for the selected exterior record. The
ordinary probabilities and moment suppliers must still be established.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace KiwiLean.R404

def keptReservoirMean {ι : Type*} [DecidableEq ι] (anchor : ι)
    (old new : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  if i = anchor then old i else (1-t)*old i+t*new i

theorem keptReservoirMean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (anchor : ι)
    (old new : ι → ℝ) (t W : ℝ) :
    W + (∑ i, keptReservoirMean anchor old new t i) =
      W + (∑ i, old i) + t * (∑ i ∈ Finset.univ.erase anchor, (new i-old i)) := by
  let change (i : ι) := if i=anchor then 0 else new i-old i
  have H (i : ι) : keptReservoirMean anchor old new t i = old i+t*change i := by
    by_cases h : i=anchor
    · simp [keptReservoirMean,change,h]
    · simp [keptReservoirMean,change,h]
      ring
  simp_rw [H,Finset.sum_add_distrib,← Finset.mul_sum]
  have e : (∑ i, change i) = ∑ i ∈ Finset.univ.erase anchor, (new i-old i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ anchor)]
    simp only [change,ite_eq_left rfl,add_zero]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [e]
  ring

theorem exists_reservoir_mean_tilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (anchor : ι) (old new : ι → ℝ) {W target : ℝ}
    (hstart : W+(∑ i, old i) ≤ target)
    (hend : target ≤ W+(∑ i, keptReservoirMean anchor old new (1/2) i)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧
      W+(∑ i, keptReservoirMean anchor old new t i) = target ∧
      keptReservoirMean anchor old new t anchor = old anchor := by
  let B := W+(∑ i, old i)
  let G := ∑ i ∈ Finset.univ.erase anchor, (new i-old i)
  rw [keptReservoirMean_eq] at hend
  change B ≤ target at hstart
  change target ≤ B+1/2*G at hend
  have hG : 0 ≤ G := by linarith
  by_cases h : G=0
  · have eq : B=target := by linarith
    refine ⟨0,le_rfl,by norm_num,?_,by simp [keptReservoirMean]⟩
    rw [keptReservoirMean_eq,zero_mul,add_zero]
    exact eq
  · have hGp := lt_of_le_of_ne hG (Ne.symm h)
    let t := (target-B)/G
    refine ⟨t,div_nonneg (sub_nonneg.mpr hstart) hG,
      (div_le_iff₀ hGp).2 (by linarith only [hend]),?_,by simp [keptReservoirMean]⟩
    rw [keptReservoirMean_eq]
    change B+t*G = target
    rw [div_mul_cancel₀ _ h]
    ring

theorem half_tilt_large {ι : Type*} [Fintype ι] [DecidableEq ι]
    (anchor : ι) (old new : ι → ℝ) {W A : ℝ}
    (hW : 0 ≤ W) (hold : ∀ i, 0 ≤ old i)
    (hnew : ∀ i, i ≠ anchor → 4*A ≤ new i) :
    2*A*((Fintype.card ι-1:ℕ):ℝ) ≤
      W+(∑ i, keptReservoirMean anchor old new (1/2) i) := by
  let I := Finset.univ.erase anchor
  have hi : I.card = Fintype.card ι-1 := Finset.card_erase_of_mem (Finset.mem_univ _)
  have H : W+(∑ i, keptReservoirMean anchor old new (1/2) i) =
      W+(∑ i ∈ I, keptReservoirMean anchor old new (1/2) i)+old anchor := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ anchor),add_assoc]
    simp [keptReservoirMean,I]
  rw [H,← hi,← show (∑ _i ∈ I, 2*A) = 2*A*(I.card:ℝ) by simp [mul_comm]]
  have ha : (∑ _i ∈ I, 2*A) ≤ ∑ i ∈ I, keptReservoirMean anchor old new (1/2) i := by
    apply Finset.sum_le_sum
    intro i hi'
    have h := Finset.ne_of_mem_erase hi'
    simp only [keptReservoirMean,ite_eq_right h]
    linarith only [hold i,hnew i h]
  linarith only [ha,hW,hold anchor]

#print axioms exists_reservoir_mean_tilt
#print axioms half_tilt_large

end KiwiLean.R404

import KiwiLean.Wave5_6Continuation.ChamberIntegral
import KiwiLean.Wave5_6Continuation.Moments
import KiwiLean.Wave5_6Continuation.OrderApprox
import KiwiLean.Wave5_6PoleLocation

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open KiwiLean.Wave5_6.General
open scoped unitInterval ENNReal BigOperators

def patternMatches {m : ℕ} (sPat : Perm (m+1)) (a : Tape (m+1)) : Prop :=
  ∀ i j, a i < a j ↔ sPat i < sPat j

def avoidanceWeight {m : ℕ} (sPat : Perm (m+1)) (a : Tape (m+1)) : ℂ := by
  classical
  exact if patternMatches sPat a then 0 else 1

theorem measurable_avoidanceWeight {m : ℕ} (sPat : Perm (m+1)) : Measurable (avoidanceWeight sPat) := by
  classical
  exact Measurable.ite (measurable_chamber sPat) measurable_const measurable_const

theorem norm_avoidanceWeight {m : ℕ} (sPat : Perm (m+1)) (a : Tape (m+1)) :
    ‖avoidanceWeight sPat a‖ ≤ 1 := by unfold avoidanceWeight; split <;> simp

theorem order_avoidanceWeight {m : ℕ} (sPat : Perm (m+1)) (a b : Tape (m+1)) (h : sameOrder a b) :
    avoidanceWeight sPat a = avoidanceWeight sPat b := by
  have he : patternMatches sPat a ↔ patternMatches sPat b := by
    constructor <;> intro H i j
    · exact (h i j).symm.trans (H i j)
    · exact (h i j).trans (H i j)
  by_cases ha : patternMatches sPat a
  · simp [avoidanceWeight,ha,he.mp ha]
  · have hb : ¬ patternMatches sPat b := fun hb => ha (he.mpr hb)
    simp [avoidanceWeight,ha,hb]

theorem chamber_pattern {m r : ℕ} (sPat : Perm (m+1))
    (p : Perm (m+r)) (a : Tape (m+r)) (ha : a ∈ chamber p) (j : Fin r) :
    patternMatches sPat (slide a j.val (by have := j.isLt; omega)) ↔
      hasGeneralPattern («σ»:=sPat) (permSeq p) j.val := by
  unfold patternMatches hasGeneralPattern
  have H (i : Fin (m+1)) : j.val+i.val < m+r := by have := j.isLt; have := i.isLt; omega
  simp only [slide,permSeq,H,dite_true]
  constructor <;> intro h k l
  · exact (ha _ _).symm.trans (h k l)
  · exact (ha _ _).trans (h k l)

theorem tapeWeight_chamber {m r : ℕ} (sPat : Perm (m+1)) (p : Perm (m+r))
    (a : Tape (m+r)) (ha : a ∈ chamber p) :
    tapeWeight (avoidanceWeight sPat) a = if (occurrences («σ»:=sPat) p) = ∅ then 1 else 0 := by
  classical
  by_cases h : (occurrences («σ»:=sPat) p) = ∅
  · simp only [h,ite_true,tapeWeight]
    apply Finset.prod_eq_one
    intro j _
    have hn : ¬ patternMatches sPat (slide a j.val (by have := j.isLt; omega)) := by
      intro H
      have havej := j.isLt
      have hj : j.val + (m+1) ≤ m+r := by omega
      have he : (⟨j.val, by omega⟩ : Fin (m+r)) ∈ occurrences («σ»:=sPat) p := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,(chamber_pattern sPat p a ha j).mp H⟩
      simp [h] at he
    simp [avoidanceWeight,hn]
  · simp only [h,ite_false,tapeWeight]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨_,hb,hp⟩ := Finset.mem_filter.mp hi
    let j : Fin r := ⟨i.val,by omega⟩
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [avoidanceWeight,(chamber_pattern sPat p a ha j).mpr hp]

theorem avoidance_shift_moment {m : ℕ} (sPat : Perm (m+1)) (r : ℕ) :
    volumeAverage m ((shiftOp (avoidanceWeight sPat) (measurable_avoidanceWeight sPat)
      (norm_avoidanceWeight sPat) ^ r) (ones m)) = ((avoidCoeff («σ»:=sPat) (m+r) : ℝ):ℂ) := by
  classical
  rw [shift_moment,chamber_integral _ (fun p => if (occurrences («σ»:=sPat) p) = ∅ then 1 else 0)
    (tapeWeight_chamber sPat)]
  rw [avoidCoeff]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.real_smul,Complex.ofReal_inv]
  rw [mul_comm,← div_eq_mul_inv]
  congr 1
  unfold avoidanceCount
  rw [Finset.card_filter]
  push_cast
  norm_cast

#print axioms avoidance_shift_moment
end
end KiwiLean.Wave5_6.Continuation

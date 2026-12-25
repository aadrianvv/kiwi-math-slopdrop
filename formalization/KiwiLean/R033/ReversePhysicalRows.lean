import KiwiLean.R033.ReversePhysicalBlock

/-! Differences of the cumulative physical observations recover exactly
one translated original slab. This is a pathwise identity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverse_cover {h K : ℕ} (size : (h:ℝ)+2 = actualStart K) :
    prefixCover h = K := by
  apply le_antisymm
  · by_contra! p
    exact (actualStart_cover_lt p).ne size.symm
  apply actualStart_strictMono.le_iff_le.mp
  rw [← size,actualStart_eq]
  exact add_le_add (by exact_mod_cast prefixCover_large h) le_rfl

theorem reverse_low_sum (F : FBM (1/2)) {h k : ℕ} (hk : k ≤ prefixCover h)
    (e : ℕ → F.Ω) (t : ℝ) :
    physicalHalfRead F h e (cutClock k) false t =
      ∑ i ∈ range k, ordinaryRefPulse F i ((h:ℝ)+2) (e i) t := by
  unfold physicalHalfRead splitRead
  rw [← sum_subset (range_mono hk) (by
    intro i _ hi
    have le := cutClock_strictMono.monotone (le_of_not_gt (mt mem_range.mpr hi))
    simp [le])]
  apply sum_congr rfl
  intro i hi
  simp [not_le.mpr (cutClock_strictMono (mem_range.mp hi))]

theorem reverse_history_read (F : FBM.{0} (1/2)) {h K : ℕ} (size : (h:ℝ)+2 = actualStart K)
    (sg : Bool) (s : ℝ) (z : DyadicWorld F) (j : ℕ) (t : ℝ) :
    reversePhysicalHistory F h K sg s z j t =
      ∑ i ∈ range (K-j), ordinaryRefPulse F i ((h:ℝ)+2) (cutSign sg (z i).1)
        (t + (cutClock K-s)) := by
  change physicalHalfRead F h _ (cutClock (K-j)) false (t+(cutClock (K-j)-reverseClock s j)) = _
  rw [reverse_low_sum F (show K-j ≤ prefixCover h by rw [reverse_cover size]; omega)]
  by_cases hj : j ≤ K
  · rw [reverseClock_translate s hj]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hj)]

theorem reverse_physical_row (F : FBM.{0} (1/2)) {h K : ℕ} (size : (h:ℝ)+2 = actualStart K)
    (sg : Bool) (s : ℝ) (z : DyadicWorld F) {j : ℕ} (hj : j < K) :
    reverseRows (reversePhysicalHistory F h K sg s z) j =
      (reversePhysicalBlock F s hj).path (cutSign sg (z (K-(j+1))).1) := by
  ext t
  rw [reverseRows,ContinuousMap.sub_apply,reverse_history_read F size,reverse_history_read F size]
  let i := K-(j+1)
  have next : K-j = i+1 := by unfold i; omega
  rw [next,sum_range_succ,add_sub_cancel_left,ordinaryRefPulse]
  have endp : actualStart i + 2*((2^i : ℕ):ℝ) = actualStart (K-j) := by
    rw [next]
    simp only [actualStart,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring
  have cap : actualStart (K-j) ≤ (h:ℝ)+2 := size.symm ▸
    actualStart_strictMono.monotone (Nat.sub_le ..)
  have lt : actualStart i < actualStart (K-j) :=
    actualStart_strictMono (by rw [next]; omega)
  rw [endp,min_eq_right cap,clipBrownRead_lt F lt]
  rfl

#print axioms reverse_physical_row
end KiwiLean.R033

import KiwiLean.Wave5_6Continuation.ActualMoments

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory Filter
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
open scoped unitInterval ENNReal BigOperators Topology Ring

def avoidTransfer {m : ℕ} (sPat : Perm (m+1)) : End (BM (Tape m)) :=
  shiftOp (avoidanceWeight sPat) (measurable_avoidanceWeight sPat) (norm_avoidanceWeight sPat)

theorem avoidTransfer_norm {m : ℕ} (sPat : Perm (m+1)) : ‖avoidTransfer sPat‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply BM.norm_le (norm_nonneg _)
  intro x
  exact kernelValue_bound volume (fun p : Tape m × ↑I => norm_avoidanceWeight sPat (tapeSnoc p.1 p.2))
    takeStep f x

theorem avoidCoeff_small {m n : ℕ} (sPat : Perm (m+1)) (h : n ≤ m) :
    avoidCoeff («σ»:=sPat) n = 1 := by
  classical
  have H (p : Perm n) : occurrences («σ»:=sPat) p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := (Finset.mem_filter.mp hi).2.1
    omega
  simp [avoidCoeff,avoidanceCount,H,Fintype.card_perm,Fintype.card_fin,Nat.factorial_ne_zero]

theorem avoidCoeff_bounds {m : ℕ} (sPat : Perm (m+1)) (n : ℕ) :
    0 ≤ avoidCoeff («σ»:=sPat) n ∧ avoidCoeff («σ»:=sPat) n ≤ 1 := by
  have H : avoidanceCount («σ»:=sPat) n ≤ n.factorial := by
    unfold avoidanceCount
    simpa [Fintype.card_perm,Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Perm n)) _
  unfold avoidCoeff
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast H

theorem scalar_resolvent_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : End E) (x : E) (L : E →L[ℂ] ℂ) {z : ℂ} (h : ‖z • T‖ < 1) :
    L (zResolvent T z x) = ∑' k : ℕ, z^k * L ((T^k) x) := by
  have hs := summable_geometric_of_norm_lt_one h
  let eval : End E →L[ℂ] ℂ := L.comp (ContinuousLinearMap.apply ℂ E x)
  change eval (zResolvent T z) = _
  rw [show zResolvent T z = ∑' k : ℕ, (z • T)^k from (geom_series_eq_inverse _ h).symm,
    eval.map_tsum hs]
  apply tsum_congr
  intro j
  simp [eval,smul_pow]

theorem avoidance_germ_eq_resolvent {m : ℕ} (sPat : Perm (m+1)) {z : ℂ} (hz : ‖z‖ < 1) :
    (complexSeries (avoidanceEGF («σ»:=sPat))).sum z =
      (∑ j ∈ Finset.range m, z^j) + z^m * volumeAverage m (zResolvent (avoidTransfer sPat) z (ones m)) := by
  have hT : ‖z • avoidTransfer sPat‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (avoidTransfer_norm sPat)).trans_lt hz
  have hS : Summable (fun k : ℕ => (((avoidCoeff («σ»:=sPat) k):ℝ):ℂ) * z^k) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_norm_bounded
    intro k
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (avoidCoeff_bounds sPat k).1,norm_pow]
    exact mul_le_of_le_one_left (by positivity) (avoidCoeff_bounds sPat k).2
  rw [scalar_resolvent_tsum _ _ _ hT]
  change FormalMultilinearSeries.ofScalarsSum
    (fun n => (((PowerSeries.coeff n (avoidanceEGF («σ»:=sPat))):ℝ):ℂ)) z = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [avoidanceEGF,PowerSeries.coeff_mk,smul_eq_mul]
  rw [← hS.sum_add_tsum_nat_add m]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [avoidCoeff_small sPat (Nat.le_of_lt (Finset.mem_range.mp hj))]
    simp
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [show volumeAverage m ((avoidTransfer sPat ^ j) (ones m)) =
      (((avoidCoeff («σ»:=sPat) (m+j)):ℝ):ℂ) from avoidance_shift_moment sPat j]
    rw [show j+m=m+j by omega,pow_add]
    ring

/-- Meromorphic continuation of the actual pure consecutive-pattern
avoidance EGF, obtained from the uniform-cube transfer operator. -/
theorem actual_avoidance_meromorphic {m : ℕ} (hm : 0 < m) (sPat : Perm (m+1)) :
    ∃ G : ℂ → ℂ, (∀ z, MeromorphicAt G z) ∧
      G =ᶠ[𝓝 0] (complexSeries (avoidanceEGF («σ»:=sPat))).sum := by
  obtain ⟨F,hF,hg⟩ := shiftOp_scalar_meromorphic hm (avoidanceWeight sPat)
    (measurable_avoidanceWeight sPat) (norm_avoidanceWeight sPat) (order_avoidanceWeight sPat)
    (ones m) (volumeAverage m)
  let G (z : ℂ) := (∑ j ∈ Finset.range m, z^j) + z^m * F z
  refine ⟨G,?_,?_⟩
  · intro z
    have a : AnalyticAt ℂ (fun z : ℂ => ∑ j ∈ Finset.range m, z^j) z := by fun_prop
    have b : AnalyticAt ℂ (fun z : ℂ => z^m) z := by fun_prop
    exact a.meromorphicAt.add (b.meromorphicAt.mul (hF z).meromorphicAt)
  have he : {z : ℂ | ‖z‖ < 1} ∈ 𝓝 (0:ℂ) := by
    simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1:ℝ))
  filter_upwards [hg,he] with z hz hZ
  rw [avoidance_germ_eq_resolvent sPat hZ]
  simp [G,hz,avoidTransfer]

#print axioms actual_avoidance_meromorphic
end
end KiwiLean.Wave5_6.Continuation

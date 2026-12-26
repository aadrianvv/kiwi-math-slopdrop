import KiwiLean.R007.LowerTilt

/-! # Reverse transfer from the full interval to the finite Gaussian array -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal Finset
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem positive_samples (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K H : ℕ} (hK : 0 < K) {T : ℝ} (ht : 0 ≤ T) (ht' : log H ≤ log K + T) (δ : ℝ) :
    P.real (softInterval J (log K) T (-δ)) ≤ P.real (stationaryGrid J K H (-δ)) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  obtain ⟨B,_,hc,he⟩ := continuous_white_field law
  let t (i : ℚ) := log K + KiwiLean.P4a.grid T i
  have hneg (i : ℚ) : ∀ᵐ ω ∂P, J (tests (log K) T i) ω = -J (load (t i)) ω := by
    rw [tests,map_neg]
    exact Lp.coeFn_neg _
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.mpr hneg,ae_all_iff.mpr (fun i => he (t i)),
    ae_all_iff.mpr (fun k : ℕ => he (log k))] with ω hw hx hy
  intro hw' k hk hh
  have h1 : Continuous (fun x => δ - B (log K + x) ω) :=
    continuous_const.sub ((hc ω).comp (continuous_const.add continuous_id))
  have h2 : ∀ x ∈ Set.Icc (0:ℝ) T, δ - B (log K + x) ω ≤ 0 := by
    apply (KiwiLean.P4a.grid_test ht h1).mp
    intro i
    have hu := hw' i
    rw [hw i,hx i] at hu
    exact sub_nonpos.mpr (neg_le_neg_iff.mp hu)
  have hlo : log K ≤ log k := log_le_log (by positivity : 0 < (K:ℝ)) (by exact_mod_cast hk)
  have hhi : log k ≤ log H := log_le_log (by exact_mod_cast hK.trans_le hk : 0 < (k:ℝ)) (by exact_mod_cast hh)
  have hv := h2 (log k - log K) ⟨by linarith,by linarith⟩
  rw [show log K + (log k - log K) = log k by ring] at hv
  rw [hy k,neg_neg]
  exact sub_nonpos.mp hv

theorem reverse_error_tail (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {M s : ℝ} (hM : 0 < M) (hs : 0 ≤ s)
    {d K H k : ℕ} (hK : 0 < K) (hk : K ≤ k) (hh : k ≤ H) (h : H ≤ d)
    (hd : (d:ℝ) ≤ M) :
    P.real {ω | J (cellApprox M d k - capLoad k) ω ≤ -(s * √(k:ℝ))} ≤
      exp (-(s^2/(2*ratio K H d))) := by
  let u := capLoad k - cellApprox M d k
  have he := joint_gram_law law law (fun _ : Unit => -u) (fun _ : Unit => u)
    (fun _ _ => by rw [inner_neg_left,inner_neg_right,neg_neg])
  have hm : MeasurableSet {z : Unit → ℝ | z () ≤ -(s * √(k:ℝ))} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  rw [←neg_sub (capLoad k)]
  exact (congrArg ENNReal.toReal (he.measure_mem_eq hm)).trans_le
    (error_tail law hM hs hK hk hh h hd)

theorem whitePrice_lower (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {M s δ : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    {d K H : ℕ} (hK : 0 < K) (h : H ≤ d) (hd : (d:ℝ) ≤ M) :
    P.real (stationaryGrid J K H (-(δ+s))) ≤ whitePrice hM d K H (-δ) +
      ((H:ℝ)+1) * exp (-(s^2/(2*ratio K H d))) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let bad (k : ℕ) := {ω | J (cellApprox M d k - capLoad k) ω ≤ -(s * √(k:ℝ))}
  let L := Finset.Icc K H
  have hb : P.real (⋃ k ∈ L, bad k) ≤
      ((H:ℝ)+1)* exp (-(s^2/(2*ratio K H d))) := by
    apply (measureReal_biUnion_finset_le L bad).trans
    apply (sum_le_sum (s:=L) (fun k hk =>
      reverse_error_tail law hM hs hK (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 h hd)).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast (show L.card ≤ H+1 by unfold L; rw [Nat.card_Icc]; omega)
  rw [whitePrice_single,measureReal_def (μ:=whiteCells hM 0 d),
    ← (observed_law J law hM d).measure_preimage
    (measurable_singleSurvival _ _ _ _).nullMeasurableSet]
  apply le_trans _ (add_le_add le_rfl hb)
  apply le_trans _ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  have ha (k : ℕ) : ∀ᵐ ω ∂P, J (cellApprox M d k - capLoad k) ω =
      onCells (observedPath J M d ω) k - √2 * √(k:ℝ) * J (load (log k)) ω := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (J (cellApprox M d k)) (J (capLoad k)),cap_ae J k,
      onCells_ae J M d k] with ω h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3]
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  intro hw
  refine or_iff_not_imp_right.mpr fun hn k hk hh => ?_
  have hnot : ω ∉ bad k := fun he => hn (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,hh⟩,he⟩)
  have hlow : -(s*√(k:ℝ)) < J (cellApprox M d k - capLoad k) ω := lt_of_not_ge hnot
  rw [hω k] at hlow
  have h1 := hw k hk hh
  rw [neg_neg] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (k:ℝ))
  have h3 := le_mul_of_one_le_left (show 0 ≤ √(k:ℝ) * J (load (log k)) ω by
    exact mul_nonneg (sqrt_nonneg _) ((add_nonneg hδ hs).trans h1)) (by norm_num : (1:ℝ) ≤ √2)
  have h4 : δ * √(k:ℝ) ≤ onCells (observedPath J M d ω) k := by linarith
  rw [neg_neg]
  exact h4.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ δ*√(k:ℝ)).trans h4) (by norm_num))

#print axioms positive_samples
#print axioms whitePrice_lower
end KiwiLean.R007.Switch.Low

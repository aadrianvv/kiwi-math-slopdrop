import KiwiLean.R007.LogCellField

/-! # A one-sided coupling to the stationary cusp process -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Gaussian Finset
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem one_sided_tail (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (u : Driving) {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 < ρ) (hv : ‖u‖^2 ≤ ρ) :
    P.real {ω | J u ω ≤ -x} ≤ exp (-(x^2/(2*ρ))) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let t := -(x/ρ)
  have ht : t ≤ 0 := neg_nonpos.mpr (by positivity)
  have hi : Integrable (fun ω => exp (t * J u ω)) P := by
    rw [← mgf_pos_iff,mgf_gaussianReal (law u)]
    exact exp_pos _
  apply (measure_le_le_exp_mul_mgf (-x) ht hi).trans
  rw [mgf_gaussianReal (law u),←exp_add,exp_le_exp]
  push_cast
  calc
    _ ≤ -t * -x + (0*t+ρ*t^2/2) := by gcongr
    _ = _ := by dsimp [t]; field_simp; ring

def ratio (K H d : ℕ) := 1/(K:ℝ) + 2*(H:ℝ)/d

theorem error_tail (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {M s : ℝ} (hM : 0 < M) (hs : 0 ≤ s)
    {d K H k : ℕ} (hK : 0 < K) (hk : K ≤ k) (hh : k ≤ H) (h : H ≤ d)
    (hd : (d:ℝ) ≤ M) :
    P.real {ω | J (capLoad k - cellApprox M d k) ω ≤ -(s * √(k:ℝ))} ≤
      exp (-(s^2/(2*ratio K H d))) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hK.trans_le hk
  have hr : 0 < ratio K H d := by unfold ratio; positivity
  have hv : ‖capLoad k - cellApprox M d k‖^2 ≤ k * ratio K H d := by
    apply (cell_error_energy hM (hK.trans_le hk) (hh.trans h) hd).trans
    rw [ratio,mul_add,mul_one_div,←mul_div_assoc,sq,mul_left_comm (k:ℝ) 2]
    exact add_le_add ((one_le_div (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hk))
      (by gcongr)
  apply (one_sided_tail law _ (by positivity) (mul_pos hp hr) hv).trans
  rw [mul_pow,sq_sqrt hp.le]
  exact le_of_eq (by congr 2; field_simp)

def stationaryGrid (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (K H : ℕ) (δ : ℝ) :=
  {ω | ∀ k : ℕ, K ≤ k → k ≤ H → -δ ≤ J (load (log k)) ω}

theorem whitePrice_bound (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {M s δ : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    {d K H : ℕ} (hK : 0 < K) (h : H ≤ d) (hd : (d:ℝ) ≤ M) :
    whitePrice hM d K H δ ≤ P.real (stationaryGrid J K H (δ+s)) +
      ((H:ℝ)+1) * exp (-(s^2/(2*ratio K H d))) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let bad (k : ℕ) := {ω | J (capLoad k - cellApprox M d k) ω ≤ -(s * √(k:ℝ))}
  let L := Finset.Icc K H
  have hb : P.real (⋃ k ∈ L, bad k) ≤
      ((H:ℝ)+1)* exp (-(s^2/(2*ratio K H d))) := by
    apply (measureReal_biUnion_finset_le L bad).trans
    apply (sum_le_sum (s:=L) (fun k hk =>
      error_tail law hM hs hK (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 h hd)).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast (show L.card ≤ H+1 by rw [show L = _ from rfl,Nat.card_Icc]; omega)
  rw [whitePrice_single,measureReal_def,← (observed_law J law hM d).measure_preimage
    (measurable_singleSurvival _ _ _ _).nullMeasurableSet]
  apply le_trans _ (add_le_add le_rfl hb)
  apply le_trans _ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  have ha (k : ℕ) : ∀ᵐ ω ∂P, J (capLoad k - cellApprox M d k) ω =
      √2 * √(k:ℝ) * J (load (log k)) ω - onCells (observedPath J M d ω) k := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (J (capLoad k)) (J (cellApprox M d k)),cap_ae J k,
      onCells_ae J M d k] with ω h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3]
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  intro hw
  refine or_iff_not_imp_right.mpr fun hn k hk hh => ?_
  have hnot : ω ∉ bad k := fun he => hn (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,hh⟩,he⟩)
  have hlow : -(s * √(k:ℝ)) < J (capLoad k - cellApprox M d k) ω := lt_of_not_ge hnot
  rw [hω k] at hlow
  have h1 := hw k hk hh
  have h2 := mul_lt_mul_of_pos_left hlow (show 0 < √2 by positivity)
  have hp : 0 < k := hK.trans_le hk
  apply le_of_mul_le_mul_left _ (show 0 < 2*√(k:ℝ) by positivity)
  have hu : √2 ≤ 2 := by norm_num
  have h3 := mul_le_mul_of_nonneg_right hu (show 0 ≤ s * √(k:ℝ) by positivity)
  rw [mul_sub,← mul_assoc,← mul_assoc,← sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h2
  nlinarith only [h1,h2,h3,show 0 ≤ δ * √(k:ℝ) by positivity]

#print axioms whitePrice_bound
end KiwiLean.R007.Switch.Low

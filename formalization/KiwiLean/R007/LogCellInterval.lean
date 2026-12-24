import KiwiLean.R007.LogCellGuard

/-! # From sampled cuts to the full countable observation family -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal KiwiLean.P4b.Dyadic
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

def tests (a T : ℝ) (i : ℚ) : Driving := -load (a + KiwiLean.P4a.grid T i)
def softInterval (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (a T δ : ℝ) :=
  {ω | ∀ i : ℚ, J (tests a T i) ω ≤ δ}

theorem sample_interval (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K H n q : ℕ} (hn : 2^n ≤ K) (h : K ≤ H)
    {b c T : ℝ} (hb : 0 < b) (hb' : b < 1) (he : b^2 = (2:ℝ)^(-(1:ℝ)))
    (hs : 2*b^q < 1) (hc : 0 < c) (ht : 0 ≤ T) (ht' : log K + T ≤ log H)
    (δ : ℝ) :
    P.real (stationaryGrid J K H δ) ≤
      P.real (softInterval J (log K) T (δ+(2/(1-b)+1)*c*b^n)) +
        ((2*H+1:ℝ)*KiwiLean.P4b.Dyadic.moment q / (1-2*b^q)) / c^q := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  have hp : 0 < K := lt_of_lt_of_le (by positivity) hn
  have hH := hp.trans_le h
  have h0 := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hp)
  have hmax : log H ≤ (H:ℝ) := by linarith [log_le_sub_one_of_pos (by positivity : 0 < (H:ℝ))]
  have hguard := (load_guard law hb he q).tail hb.le (moment_nonneg q) hs H hc
  apply le_trans _ (add_le_add le_rfl hguard)
  apply le_trans _ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  let t (i : ℚ) := log K + KiwiLean.P4a.grid T i
  have hneg (i : ℚ) : ∀ᵐ ω ∂P, J (tests (log K) T i) ω = -J (load (t i)) ω := by
    rw [tests,map_neg]
    exact Lp.coeFn_neg _
  filter_upwards [ae_all_iff.mpr hneg,ae_all_iff.mpr (fun i => extension_load law (t i)),
    ae_all_iff.mpr (fun k : ℕ => extension_load law (log k))] with ω hw hx hy
  intro hw'
  refine or_iff_not_imp_right.mpr fun hn' i => ?_
  have hg : Guard H b c (fun x => J (load x) ω) := not_not.mp hn'
  have hmem := KiwiLean.P4a.grid_mem ht i
  have hi : log K ≤ t i := le_add_of_nonneg_right hmem.1
  have hi' : t i ≤ log H := (add_le_add le_rfl hmem.2).trans ht'
  obtain ⟨k,hk,hk',hd⟩ := log_mesh hn hi hi' hH
  have htk : |log k| ≤ H := by
    rw [abs_of_nonneg (log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hp.trans_le hk))]
    exact (log_le_log (by exact_mod_cast hp.trans_le hk : 0 < (k:ℝ)) (by exact_mod_cast hk')).trans hmax
  have hti : |t i| ≤ H := by
    rw [abs_of_nonneg (h0.trans hi)]
    exact hi'.trans hmax
  have hd' := near_values hg hb hb' hc hti htk hd
  rw [hx i,hy k,Real.dist_eq] at hd'
  rw [hw i]
  linarith only [hw' k hk hk',(abs_le.mp hd').1]

#print axioms sample_interval
end KiwiLean.R007.Switch.Low

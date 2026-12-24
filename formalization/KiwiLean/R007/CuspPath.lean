import KiwiLean.R007.PersistenceInf
import KiwiLean.R007.CountableAssociation
import KiwiLean.R007.ContinuousReference

/-! # The survival law of every continuous stationary cusp process -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Classical Topology

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {G : ℝ → Ω → ℝ} {Y : ℝ → Ω' → ℝ}

structure CuspProcess (P : Measure Ω) (G : ℝ → Ω → ℝ) : Prop where
  meas : ∀ t, Measurable (G t)
  cont : ∀ w, Continuous (fun t => G t w)
  gauss : IsGaussianProcess G P
  mean : ∀ t, (∫ w, G t w ∂P) = 0
  cov : ∀ s t, cov[G s, G t; P] = (1+|t-s|/2)*exp (-|t-s|/2)

def survival (P : Measure Ω) (G : ℝ → Ω → ℝ) (T : ℝ) :=
  P.real {w | ∀ t ∈ Icc 0 T, 0 ≤ G t w}

theorem cusp_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ G : ℝ → Ω → ℝ, CuspProcess P G := by
  obtain ⟨Ω,m,P,p,X,hm,hg,hz,hc⟩ := stationary_realisation
  obtain ⟨G,hu,hv,he⟩ := continuous_version hm hg hz hc
  have hh (t : ℝ) : (∫ w, G t w ∂P) = 0 := (integral_congr_ae (he t).symm).trans (hz t)
  refine ⟨Ω,m,P,p,G,hu,hv,hg.congr he,hh,?_⟩
  intro s t
  simp only [ProbabilityTheory.covariance,hh,sub_zero]
  exact (integral_congr_ae ((he s).symm.mul (he t).symm)).trans (hc s t)

theorem CuspProcess.negative (h : CuspProcess P G) :
    CuspProcess P (fun t w => -G t w) := by
  refine ⟨fun t => (h.meas t).neg,fun w => (h.cont w).neg,?_,?_,?_⟩
  · simpa only [smul_eq_mul,neg_one_mul] using h.gauss.smul (fun _ => (-1:ℝ))
  · intro t
    rw [integral_neg,h.mean,neg_zero]
  intro s t
  have hh := h.cov s t
  simp only [ProbabilityTheory.covariance,integral_neg,h.mean,neg_zero,sub_zero,neg_mul_neg] at hh ⊢
  exact hh

theorem grid_probability {ι : Type} [Countable ι] (hg : IsGaussianProcess G P)
    (_hm : ∀ t, Measurable (G t)) (hz : ∀ t, (∫ w, G t w ∂P) = 0)
    (hy : IsGaussianProcess Y Q) (hn : ∀ t, Measurable (Y t))
    (hw : ∀ t, (∫ w, Y t w ∂Q) = 0)
    (t u : ι → ℝ) (he : ∀ i j, cov[G (t i),G (t j); P] = cov[Y (u i),Y (u j); Q]) :
    P.real {w | ∀ i, G (t i) w ≤ 0} ≤ Q.real {w | ∀ i, Y (u i) w ≤ 0} := by
  have := hg.isProbabilityMeasure
  have := hy.isProbabilityMeasure
  let A (s : Finset ι) := {w | ∀ i : s, G (t i) w ≤ 0}
  let B (s : Finset ι) := {w | ∀ i : s, Y (u i) w ≤ 0}
  have meas (s : Finset ι) : MeasurableSet (B s) := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hn _) measurable_const
  have dec : Antitone B := by
    intro r s h w hw i
    exact hw ⟨i.val,h i.property⟩
  have all : (⋂ s, B s) = {w | ∀ i, Y (u i) w ≤ 0} := by
    ext w
    simp only [B,mem_iInter,mem_ofPred_eq]
    exact ⟨fun h i => h {i} ⟨i,Finset.mem_singleton_self _⟩,fun h _ i => h i⟩
  have L := tendsto_measure_iInter_atTop (fun s => (meas s).nullMeasurableSet) dec
    ⟨∅,measure_ne_top Q _⟩
  rw [all] at L
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp L)
  filter_upwards with s
  have hw' : P.real {w | ∀ i, G (t i) w ≤ 0} ≤ P.real (A s) := measureReal_mono (fun _ h i => h i)
  apply hw'.trans
  have hg' := centered_grid (K:=fun a b => cov[G a,G b; P]) hg hz (fun _ _ => rfl) (fun i : s => t i)
  have hy' := centered_grid (K:=fun a b => cov[Y a,Y b; Q]) hy hw (fun _ _ => rfl) (fun i : s => u i)
  have hh := slepian_barrier hg' hy' (fun i => he i i) (fun i j => (he i j).le) (fun _ => 0)
  rw [←orthant_law (gaussian_grid hg _).aemeasurable,←orthant_law (gaussian_grid hy _).aemeasurable] at hh
  exact hh

theorem CuspProcess.interval (h : CuspProcess P G) (a : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    {w | ∀ t ∈ Icc a (a+T), 0 ≤ G t w} =
      {w | ∀ i : ℚ, -G (a+KiwiLean.P4a.grid T i) w ≤ 0} := by
  ext w
  have hc : Continuous (fun t => -G (a+t) w) :=
    ((h.cont w).comp (continuous_const.add continuous_id)).neg
  simp only [mem_ofPred_eq]
  rw [KiwiLean.P4a.grid_test ht hc]
  simp only [neg_nonpos]
  constructor
  · exact fun H t ht' => H _ ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  intro H t ht'
  simpa only [add_sub_cancel] using H (t-a) ⟨by linarith [ht'.1],by linarith [ht'.2]⟩

#print axioms cusp_exists
#print axioms grid_probability
end KiwiLean.R007.Gaussian

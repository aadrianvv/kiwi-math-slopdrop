import KiwiLean.S0006.Dec23TupleTube

namespace KiwiLean.S0006.Proportional
open scoped InnerProductSpace ENNReal BigOperators
open Set MeasureTheory MeasureTheory.Measure Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def nearEvent (k : ℕ) (δ : ℝ) (e : E) : Set (Fin k → E) := {x | NearK δ e x}

lemma nearEvent_measurable (k : ℕ) (δ : ℝ) (e : E) : MeasurableSet (nearEvent k δ e) :=
  (jointEvent_open k δ).measurableSet.preimage measurable_prodMk_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma nearK_isometry {k : ℕ} (f : E ≃ₗᵢ[ℝ] E) (δ : ℝ) (e : E) (x : Fin k → E) :
    NearK δ (f e) (fun i => f (x i)) ↔ NearK δ e x := by
  simp only [NearK, ← map_smul, ← _root_.map_sum, ← map_sub, LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma nearK_scale {k : ℕ} (t : ℝ) (ht : 0 < t) (δ : ℝ) (e : E) (x : Fin k → E) :
    NearK δ (t • e) x ↔ NearK δ e x := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun i => t⁻¹*a i,?_⟩
    have heq : t • (e-∑ i, (t⁻¹*a i) • x i) = t • e-∑ i, a i • x i := by
      simp only [smul_sub,Finset.smul_sum,smul_smul,←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    rw [← heq,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at ha
    exact (mul_lt_mul_iff_right₀ ht).mp (by convert ha using 1; ring)
  · rintro ⟨a,ha⟩
    refine ⟨fun i => t*a i,?_⟩
    simp only [← smul_smul,← Finset.smul_sum,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    convert mul_lt_mul_of_pos_left ha ht using 1; ring

/-- Rotating all k points together preserves their exact iid product law. -/
lemma nearEvent_isometry_mass (k : ℕ) (r δ : ℝ) (hr : 0 < r)
    (f : E ≃ₗᵢ[ℝ] E) (e : E) :
    Measure.pi (fun _ : Fin k => ballUniform r E) (nearEvent k δ (f e)) =
      Measure.pi (fun _ : Fin k => ballUniform r E) (nearEvent k δ e) := by
  let μ := ballUniform r E
  let ν := Measure.pi (fun _ : Fin k => μ)
  let F : (Fin k → E) → (Fin k → E) := fun x i => f (x i)
  have : IsProbabilityMeasure μ := ballUniform_prob r hr
  have hf : MeasurePreserving f μ μ := ballUniform_preserving r f
  have hF : MeasurePreserving F ν ν := by
    refine ⟨Measurable.of_eval (fun i => hf.measurable.comp (measurable_pi_apply i)),?_⟩
    change (Measure.pi (fun _ : Fin k => μ)).map (fun x i => f (x i)) = _
    rw [Measure.pi_map_pi (μ:=fun _ : Fin k => μ) (f:=fun _ => f) (fun _ => hf.measurable.aemeasurable)]
    simp only [hf.map_eq,ν]
  have pre : F ⁻¹' nearEvent k δ (f e) = nearEvent k δ e := by
    ext x; exact nearK_isometry f δ e x
  have all := hF.measure_preimage (s:=nearEvent k δ (f e)) (nearEvent_measurable k δ (f e)).nullMeasurableSet
  rw [pre] at all
  exact all.symm

lemma nearEvent_same_mass (k : ℕ) (r δ : ℝ) (hr : 0 < r) (e w : E) (he : ‖e‖=1) (hw : w≠0) :
    Measure.pi (fun _ : Fin k => ballUniform r E) (nearEvent k δ w) =
      Measure.pi (fun _ : Fin k => ballUniform r E) (nearEvent k δ e) := by
  let u := (‖w‖⁻¹:ℝ) • w
  have hu : ‖u‖=1 := normalise_unit w hw
  let f := (ℝ ∙ (e-u))ᗮ.reflection
  have hf : f e = u := Submodule.reflection_sub (he.trans hu.symm)
  have hpre : nearEvent k δ u = nearEvent k δ w := by
    ext x; exact nearK_scale _ (inv_pos.mpr (norm_pos_iff.mpr hw)) δ w x
  rw [←hpre,←hf]
  exact nearEvent_isometry_mass k r δ hr f e

/-- Exact iid rotation transfer, uniform in k, n and the radius. -/
theorem iid_nearEvent_ball [Nontrivial E] (k : ℕ) (r δ : ℝ)
    (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1) (e : E) (he : ‖e‖=1) :
    Measure.pi (fun _ : Fin k => ballUniform r E) (nearEvent k δ e) ≤
      ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ E-k)) := by
  let μ := ballUniform r E
  let ν := Measure.pi (fun _ : Fin k => μ)
  have : IsProbabilityMeasure μ := ballUniform_prob r hr
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin k => μ)))
  have hzero : μ ({0}:Set E)=0 := by
    change (ballUniform r E) {0}=0
    rw [ballUniform,uniformIn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_singleton (0:E))]
    have hm : volume (({0}:Set E) ∩ closedBall 0 r) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans (by simp)) bot_le
    rw [hm,mul_zero]
  have hae : ∀ᵐ w ∂μ, w≠(0:E) := by rw [ae_iff]; simp [hzero]
  have hconstant : (fun w : E => ν (Prod.mk w ⁻¹' jointEvent k δ)) =ᵐ[μ]
      fun _ => ν (nearEvent k δ e) := by
    filter_upwards [hae] with w hw
    exact nearEvent_same_mass k r δ hr e w he hw
  have havg : (μ.prod ν) (jointEvent k δ) = ν (nearEvent k δ e) := by
    rw [prod_apply (jointEvent_open k δ).measurableSet,lintegral_congr_ae hconstant,lintegral_const,measure_univ,mul_one]
  change ν (nearEvent k δ e) ≤ _
  rw [←havg,prod_apply_symm (jointEvent_open k δ).measurableSet]
  calc
    _ ≤ ∫⁻ _ : Fin k → E, ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ E-k)) ∂ν :=
      lintegral_mono fun x => nearK_fixed_tuple r δ hr hδ hδ' x
    _ = _ := by simp

#print axioms iid_nearEvent_ball

end KiwiLean.S0006.Proportional

import KiwiLean.P5d.GaussianLine
import KiwiLean.P5d.ScalarClip

/-! Conditional Gaussian shear repair, with a threshold on two scalar
observables of the output. The discarded mass is estimated separately. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section

variable {d : ℕ} {μ : Measure (VectorD d)} {U : VectorD d →L[ℝ] ℝ}
    {s T : ℝ} {c : ℝ≥0}

def total (d : ℕ) : VectorD d →L[ℝ] ℝ :=
  ∑ i : Fin d, ContinuousLinearMap.proj i

theorem total_apply (x : VectorD d) : total d x = ∑ i, x i := by
  simp [total]

theorem total_one (d : ℕ) : total d 1 = d := by simp [total_apply]

def clip (U : VectorD d →L[ℝ] ℝ) (T : ℝ) :=
  {x | |U x| ≤ T ∧ |total d x| ≤ T}

theorem measurable_clip (U : VectorD d →L[ℝ] ℝ) (T : ℝ) : MeasurableSet (clip U T) :=
  (measurableSet_le U.continuous.abs.measurable measurable_const).inter
    (measurableSet_le (total d).continuous.abs.measurable measurable_const)

theorem shear_apply_total (s : ℝ) (x : VectorD d) :
    shear s x = x + (s * total d x) • (1 : VectorD d) := by
  funext i
  simp [shear,total_apply]

theorem shear_line (s : ℝ) (y : VectorD d) (t : ℝ) :
    shear s (y + t • (1 : VectorD d)) =
      y + ((1+s*d)*t+s*total d y) • (1 : VectorD d) := by
  rw [shear_apply_total,map_add,map_smul,total_one,smul_eq_mul,add_assoc,← add_smul]
  congr 2
  ring

variable [IsProbabilityMeasure μ]

theorem GaussianLine.integrate (h : GaussianLine μ U) {A : Set (VectorD d)}
    (hA : MeasurableSet A) :
    μ A = ∫⁻ y, μ.map U {t | y+t • (1 : VectorD d) ∈ A} ∂μ.map (residual U) := by
  let f (z : VectorD d × ℝ) := z.1 + z.2 • (1 : VectorD d)
  have hm : Measurable f := by unfold f; fun_prop
  have he : μ = ((μ.map (residual U)).prod (μ.map U)).map f := by
    rw [← h.indep.symm.map_prod_eq_prod_map_map
      (residual U).continuous.measurable.aemeasurable U.continuous.measurable.aemeasurable,
      Measure.map_map hm ((residual U).continuous.measurable.prodMk U.continuous.measurable)]
    have hi : f ∘ (fun x ↦ (residual U x,U x)) = id := by
      funext x
      exact sub_add_cancel _ _
    rw [hi,Measure.map_id]
  exact (congrArg (fun ν : Measure (VectorD d) ↦ ν A) he).trans
    ((Measure.map_apply hm hA).trans (Measure.prod_apply (hm hA)))

theorem GaussianLine.domination (h : GaussianLine μ U) (hg : CenteredLaw μ)
    (hf : FullLaw μ) (hs : 0 ≤ s)
    (hc : s*T^2 ≤ variance U μ * (1-(c:ℝ))) :
    c • (μ.map (shear s)).restrict (clip U T) ≤ μ := by
  have hu : U ≠ 0 := by
    intro hz
    have hu := h.unit
    rw [hz] at hu
    exact zero_ne_one (show (0:ℝ) = 1 from hu)
  let v := (variance U μ).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (hf U hu)
  have hc' : s*T^2 ≤ (v:ℝ) * (1-(c:ℝ)) := by
    rwa [show (v:ℝ) = variance U μ from Real.coe_toNNReal _ (hf U hu).le]
  have hy : ∀ᵐ y ∂μ.map (residual U), U y = 0 := by
    refine (ae_map_iff (residual U).continuous.measurable.aemeasurable
      (measurableSet_eq_fun U.continuous.measurable measurable_const)).mpr ?_
    exact Filter.Eventually.of_forall (fun x ↦ by
      rw [residual_apply,map_sub,map_smul,h.unit,smul_eq_mul,mul_one,sub_self])
  refine Measure.le_iff.mpr (fun A hA ↦ ?_)
  rw [Measure.smul_apply,Measure.restrict_apply hA,
    Measure.map_apply (Haar.shear_measurable s) (hA.inter (measurable_clip U T)),
    h.integrate ((Haar.shear_measurable s) (hA.inter (measurable_clip U T))),h.integrate hA]
  change (c:ℝ≥0∞) * _ ≤ _
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hy] with y hy'
  let A' := {r : ℝ | y+r • (1 : VectorD d) ∈ A ∩ clip U T}
  have hm : MeasurableSet A' := (hA.inter (measurable_clip U T)).preimage
    (show Measurable (fun r : ℝ ↦ y + r • (1 : VectorD d)) by fun_prop)
  have ha : 1 ≤ 1 + s*d := le_add_of_nonneg_right (by positivity)
  have hh : ∀ r ∈ A', |r| ≤ T ∧ |(1+s*d)*r-r+s*total d y| ≤ s*T := by
    intro r hr
    obtain ⟨hl,hu'⟩ := hr.2
    rw [map_add,hy',map_smul,h.unit,zero_add,smul_eq_mul,mul_one] at hl
    rw [map_add,map_smul,total_one,smul_eq_mul] at hu'
    refine ⟨hl,?_⟩
    rw [show (1+s*d)*r-r+s*total d y = s*(total d y + r*d) by ring,
      abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hu' hs
  have hm' : Measurable (fun t : ℝ ↦ (1+s*d)*t+s*total d y) := by fun_prop
  have hh' := scalar_clip ha hv hs hc' hm hh
  rw [Measure.map_apply hm' hm] at hh'
  rw [hg.projection U]
  simp only [Set.mem_preimage,shear_line]
  exact hh'.trans (measure_mono (fun _ hx ↦ hx.1))

#print axioms GaussianLine.domination
end
end KiwiLean.P5d

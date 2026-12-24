import KiwiLean.P5d.SmoothDensity
import KiwiLean.P5d.HaarGaussian

/-! Advancing one letter into a Gaussian smoothing window. The
window variance goes up by exactly one, independent of dimension. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory ProbabilityTheory Real Filter Matrix Finset
noncomputable section

def bump (w : ℝ) := √(w^2 + 1)

theorem bump_sq (w : ℝ) : (bump w)^2 = w^2 + 1 := Real.sq_sqrt (by positivity)

theorem bump_inc (w : ℝ) : w < bump w := by
  have hp : 0 ≤ bump w := sqrt_nonneg _
  nlinarith only [bump_sq w,hp]

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
  {μ G : ProbabilityMeasure (VectorD d)} {w B : ℝ} {f : VectorD d → ℝ}

def blur (G : ProbabilityMeasure (VectorD d)) (w : ℝ) (f : VectorD d → ℝ) (y : VectorD d) :=
  ∫ z, f (y+w • z) ∂(G : Measure (VectorD d))

def addStep (μ G : ProbabilityMeasure (VectorD d)) (w : ℝ) (f : VectorD d → ℝ)
    (y : VectorD d) := ∫ x, blur G w f (y+x) ∂(μ : Measure (VectorD d))

def smoothSum (μ G : ProbabilityMeasure (VectorD d)) (r : ℕ) (w : ℝ)
    (f : VectorD d → ℝ) := ∫ v, blur G w f (∑ j, v j) ∂packet μ r

theorem Test.blur (h : Test B f) (G : ProbabilityMeasure (VectorD d)) (w : ℝ) :
    Test B (Smooth.blur G w f) :=
  (h.comp (g := fun a : VectorD d × VectorD d ↦ a.1+w • a.2) (by fun_prop)).average _

theorem Test.addStep (h : Test B f) (μ G : ProbabilityMeasure (VectorD d)) (w : ℝ) :
    Test B (Smooth.addStep μ G w f) :=
  ((h.blur G w).comp (g := fun a : VectorD d × VectorD d ↦ a.1+a.2) (by fun_prop)).average _

theorem Test.total (h : Test B f) (r : ℕ) :
    Test B (fun v : Fin r → VectorD d ↦ f (∑ j, v j)) := h.comp (by fun_prop)

theorem packet_succ (μ : ProbabilityMeasure (VectorD d)) (r : ℕ) (h : Test B f) :
    (∫ v, f (∑ j, v j) ∂packet μ (r+1)) =
      ∫ v, ∫ x, f ((∑ j, v j)+x) ∂(μ : Measure (VectorD d)) ∂packet μ r := by
  let F (a : VectorD d × (Fin r → VectorD d)) := f ((∑ j, a.2 j)+a.1)
  have hf : Test B F := h.comp (by fun_prop)
  refine Eq.trans (b := ∫ a, F a ∂(μ : Measure (VectorD d)).prod (packet μ r)) ?_
    (integral_prod_symm F (hf.integrable _))
  unfold packet
  rw [← ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (r+1) ↦ (μ : Measure (VectorD d))) 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.sum_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.cons_zero,cast_eq]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only [F]
  rw [add_comm]

theorem smooth_succ (μ G : ProbabilityMeasure (VectorD d)) (r : ℕ)
    (w : ℝ) (h : Test B f) :
    smoothSum μ G (r+1) w f = ∫ v, addStep μ G w f (∑ j, v j) ∂packet μ r :=
  packet_succ μ r (h.blur G w)

theorem step_rotation (S : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ) :
    let G := (stepLaw S : Measure (VectorD d))
    (G.prod G).map (ContinuousLinearMap.rotation θ) = G.prod G := by
  have h : CenteredLaw (stepLaw S : Measure (VectorD d)) :=
    fun L ↦ ⟨_,(step_matching S L).map_eq⟩
  let _ := h.gaussian
  exact IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero h.mean θ

theorem gaussian_advance (S : Matrix (Fin d) (Fin d) ℝ) (hw : 1 ≤ w)
    (h : Test B f) (y : VectorD d) :
    addStep (stepLaw S) (stepLaw S) w f y = blur (stepLaw S) (bump w) f y := by
  let G := (stepLaw S : Measure (VectorD d))
  let θ := arccos (bump w)⁻¹
  let T := ContinuousLinearMap.rotation (E := VectorD d) θ
  have hb : 1 < bump w := hw.trans_lt (bump_inc _)
  have hp : 0 < bump w := zero_lt_one.trans hb
  have ha : 0 ≤ (bump w)⁻¹ := by positivity
  have ha' : (bump w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb.le
  have hc : cos θ = (bump w)⁻¹ := cos_arccos (by linarith only [ha]) ha'
  have hs : sin θ = w/bump w := by
    unfold θ
    rw [sin_arccos,Real.sqrt_eq_iff_eq_sq (by nlinarith only [ha,ha']) (by positivity)]
    field_simp
    linarith only [bump_sq w]
  let F (p : VectorD d × VectorD d) := f (y+bump w • p.1)
  have he (p : VectorD d × VectorD d) : F (T p) = f (y+p.1+w • p.2) := by
    unfold F T
    rw [ContinuousLinearMap.rotation_apply,hc,hs]
    dsimp only
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hp.ne',mul_div_cancel₀ _ hp.ne',
      one_smul,add_assoc]
  have hi : Test B F := h.comp (by fun_prop)
  have ht := step_rotation S θ
  change (G.prod G).map T = G.prod G at ht
  have hm := integral_map (μ := G.prod G) T.continuous.measurable.aemeasurable
    (hi.meas.aestronglyMeasurable (μ := (G.prod G).map T))
  rw [ht,integral_prod F (hi.integrable _),
    integral_prod _ ((hi.comp T.continuous.measurable).integrable _)] at hm
  simp only [he,integral_const,probReal_univ,one_smul,F] at hm
  exact hm.symm

theorem gaussian_recurse (S : Matrix (Fin d) (Fin d) ℝ) (hw : 1 ≤ w)
    (h : Test B f) (r : ℕ) :
    smoothSum (stepLaw S) (stepLaw S) (r+1) w f =
      smoothSum (stepLaw S) (stepLaw S) r (bump w) f := by
  rw [smooth_succ _ _ _ _ h]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ gaussian_advance S hw h _)

#print axioms smooth_succ
#print axioms gaussian_advance
#print axioms gaussian_recurse
end
end KiwiLean.P5d.Smooth
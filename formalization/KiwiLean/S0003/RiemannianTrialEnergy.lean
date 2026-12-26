import KiwiLean.S0003.SmoothTrialTransplant
import KiwiLean.S0003.GenuineGramIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Genuine physical energy comparison in the upper direction. It produces
a continuous compact majorant to the actual derivative of the transplanted
test and integrates this majorant in the original Gram volume. The determinant
cost and the coordinate-to-geodesic metric cost appear separately. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric Filter MeasureTheory Manifold
open scoped Bundle NNReal ENNReal ContDiff Topology Manifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun (x:M) => TangentSpace I x)] [IsManifold I 1 M] in
set_option backward.isDefEq.respectTransparency false in
theorem trial_mvfderiv_congr {f g:M→ℝ} {p:M} (hp:f=ᶠ[𝓝 p]g):
    mvfderiv I f p=mvfderiv I g p:=by
  ext v
  exact congrArg (fun A=>A v) (hp.mfderiv_eq (I:=I) (I':=𝓘(ℝ,ℝ)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem trial_chart_gradient (o:M) {F:E→ℝ} (fc:ContDiff ℝ 1 F) {p:M}
    (ps:p∈(extChartAt I o).source) {L:ℝ} (hn:0≤L)
    (bound:‖mfderiv I 𝓘(ℝ,E) (extChartAt I o) p‖≤L):
    ‖mvfderiv I (chartTrial I o F) p‖^2≤L^2*‖fderiv ℝ F ((extChartAt I o) p)‖^2:=by
  let e:=extChartAt I o
  have sm:MDifferentiableAt I 𝓘(ℝ,E) e p:=mdifferentiableAt_extChartAt
    (by rwa [←extChartAt_source I o])
  have ss:MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) F (e p):=
    (contMDiffAt_iff_contDiffAt.mpr fc.contDiffAt).mdifferentiableAt one_ne_zero
  have low:‖mvfderiv I (chartTrial I o F) p‖≤L*‖fderiv ℝ F (e p)‖:=by
    rw [trial_mvfderiv_congr (chartTrial_near o F ps),mvfderiv_comp p ss sm,mvfderiv_eq_fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn (ContinuousLinearMap.opNorm_nonneg _))
    intro v
    let T:=NormedSpace.fromTangentSpace (𝕜:=ℝ) (e p)
    have iso:‖T (mfderiv I 𝓘(ℝ,E) e p v)‖=‖mfderiv I 𝓘(ℝ,E) e p v‖:=rfl
    have d:‖mfderiv I 𝓘(ℝ,E) e p v‖≤L*‖v‖:=(ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg v))
    change ‖fderiv ℝ F (e p) (T (mfderiv I 𝓘(ℝ,E) e p v))‖≤_
    exact ((fderiv ℝ F (e p)).le_opNorm _).trans (by rw [iso];calc
      _ ≤ ‖fderiv ℝ F (e p)‖*(L*‖v‖):=mul_le_mul_of_nonneg_left d (ContinuousLinearMap.opNorm_nonneg _)
      _ = _:=by ring)
  simpa only [mul_pow] using (sq_le_sq₀ (ContinuousLinearMap.opNorm_nonneg _)
    (mul_nonneg hn (ContinuousLinearMap.opNorm_nonneg _))).mpr low

set_option backward.isDefEq.respectTransparency false in
theorem actual_transplant_majorant (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M)
    (F:E→ℝ) (fc:ContDiff ℝ 1 F) {C:Set E} (cc:IsCompact C) (ct:C⊆(extChartAt I o).target)
    (outside:∀x∉C,F x=0) {L j:ℝ} (ln:0≤L) (jn:0≤j)
    (jc:ContinuousOn (fun x=>(chartGramDensity I o x).toReal) C)
    (high:∀x∈C,(chartGramDensity I o x).toReal≤j)
    (back:∀x∈C,‖mfderiv I 𝓘(ℝ,E) (extChartAt I o) ((extChartAt I o).symm x)‖≤L):
    ∃ h:M→ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀p,‖mvfderiv I (chartTrial I o F) p‖^2≤h p) ∧
      (∫p,h p ∂ν)≤(j*L^2)*(∫x,‖fderiv ℝ F x‖^2 ∂volume):=by
  let e:=extChartAt I o
  let K:=e.symm '' C
  have kc:IsCompact K:=cc.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono ct)
  let q:=fun x:E=>L^2*‖fderiv ℝ F x‖^2
  have qe (x:E) (nx:x∉C):q x=0:=by
    have loc:F=ᶠ[𝓝 x] fun _=>0:=by
      filter_upwards [cc.isClosed.isOpen_compl.mem_nhds nx] with y hy
      exact outside y hy
    simp [q,loc.fderiv_eq]
  have qc:Continuous q:=continuous_const.mul ((fc.continuous_fderiv one_ne_zero).norm.pow 2)
  let h:=chartTrial I o q
  have hc:Continuous h:=chartTrial_continuous o qc cc ct qe
  have ho:∀p∉K,h p=0:=fun _ hp=>chartTrial_vanishes o q qe hp
  have cs:HasCompactSupport h:=HasCompactSupport.intro kc ho
  refine ⟨h,hc,cs,?_,?_⟩
  · intro p
    by_cases hp:p∈K
    · obtain ⟨x,hx,rfl⟩:=hp
      rw [show h (e.symm x)=q x from chartTrial_exact o q (ct hx)]
      have b:=trial_chart_gradient o fc (e.map_target (ct hx)) ln (back x hx)
      change ‖mvfderiv I (chartTrial I o F) (e.symm x)‖^2 ≤ L^2*‖fderiv ℝ F (e (e.symm x))‖^2 at b
      rw [e.right_inv (ct hx)] at b
      exact b
    · have zero:chartTrial I o F=ᶠ[𝓝 p] fun _=>0:=by
        filter_upwards [kc.isClosed.isOpen_compl.mem_nhds hp] with x hx
        exact chartTrial_vanishes o F outside hx
      rw [trial_mvfderiv_congr zero,mvfderiv_const,ContinuousLinearMap.opNorm_zero,ho p hp]
      norm_num
  · rw [←setIntegral_eq_integral_of_forall_compl_eq_zero ho,
      true_chart_integral_price ν vol o C cc ct jc h hc.aestronglyMeasurable]
    have w (x:E) (hx:x∈C):h (e.symm x)=q x:=chartTrial_exact o q (ct hx)
    have qi:IntegrableOn q C volume:=qc.continuousOn.integrableOn_compact cc
    have gi:Integrable (fun x=>‖fderiv ℝ F x‖^2) volume:=by
      let g:E→ℝ:=fun x=>‖fderiv ℝ F x‖^2
      have gc:Continuous g:=(fc.continuous_fderiv one_ne_zero).norm.pow 2
      have gs:HasCompactSupport g:=HasCompactSupport.intro cc (by
        intro x hx
        have loc:F=ᶠ[𝓝 x] fun _=>0:=by
          filter_upwards [cc.isClosed.isOpen_compl.mem_nhds hx] with y hy
          exact outside y hy
        simp [g,loc.fderiv_eq])
      exact gc.integrable_of_hasCompactSupport gs
    calc
      _ ≤ ∫x in C,j*q x ∂volume:=by
        apply integral_mono_of_nonneg _ (qi.const_mul _)
        · filter_upwards [ae_restrict_mem cc.measurableSet] with x hx
          rw [w x hx];exact mul_le_mul_of_nonneg_right (high x hx) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        · filter_upwards [ae_restrict_mem cc.measurableSet] with x hx
          rw [w x hx];exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = j*(L^2*∫x in C,‖fderiv ℝ F x‖^2 ∂volume):=by simp only [q,integral_const_mul]
      _ ≤ _:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (setIntegral_le_integral gi
        (Eventually.of_forall (fun _=>sq_nonneg _))) (mul_nonneg jn (sq_nonneg _))

#print axioms trial_chart_gradient
#print axioms actual_transplant_majorant
end KiwiLean.S0003

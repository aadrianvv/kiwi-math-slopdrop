import KiwiLean.P4a.ScalarConcentration
import KiwiLean.P4a.IsonormalLaw

/-! Anti-concentration of a supremum over a countable observation family.
A unit vector with uniformly positive inner products supplies one scalar
Gaussian direction. No nonsingularity of the residual is needed. -/
namespace KiwiLean.P4a.Isonormal
open Set ProbabilityTheory MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P}

theorem level_band [Countable ι]
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (a : ι → E) {b : E} (hb : ⟪b,b⟫ = 1) {κ : ℝ} (hk : 0 < κ)
    (hs : ∀ i, κ ≤ ⟪a i,b⟫) (g : ι → ℝ) {u v : ℝ} (huv : u ≤ v) :
    P.real ({ω | ∀ i, J (a i) ω ≤ g i + v} \
      {ω | ∀ i, J (a i) ω ≤ g i + u}) ≤ (v-u)/κ := by
  let _ := (hJ b).hasGaussianLaw.isProbabilityMeasure
  let c := fun i ↦ ⟪a i,b⟫
  let w := fun i ↦ a i - c i • b
  let W := fun ω i ↦ J (w i) ω
  have hw (i : ι) : ⟪w i,b⟫ = 0 := by
    simp only [w,c,inner_sub_left,real_inner_smul_left,hb,mul_one,sub_self]
  have hi : IndepFun W ⇑(J b) P :=
    (eval_indep hJ w (fun _ : Unit ↦ b) (fun i _ ↦ hw i)).comp
      measurable_id (measurable_pi_apply ())
  have hW : Measurable W := Measurable.of_eval (fun _ ↦ eval_meas _ _)
  have hg : P.map ⇑(J b) = gaussianReal 0 1 := by
    have hn : ‖b‖₊^2 = 1 := by
      rw [real_inner_self_eq_norm_sq] at hb
      apply NNReal.eq
      simpa only [NNReal.coe_pow,coe_nnnorm,NNReal.coe_one] using hb
    rw [(hJ b).map_eq,hn]
  have hr : ∀ᵐ ω ∂P, ∀ i, W ω i + c i * J b ω = J (a i) ω := by
    refine ae_all_iff.mpr fun i ↦ ?_
    dsimp only [W,w]
    rw [map_sub,map_smul]
    filter_upwards [Lp.coeFn_sub (J (a i)) (c i • J b),Lp.coeFn_smul (c i) (J b)]
      with ω h₁ h₂
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,sub_add_cancel]
  let T := fun r : ℝ ↦ {p : (ι → ℝ) × ℝ | ∀ i, p.1 i + c i * p.2 ≤ g i + r}
  have ht (r : ℝ) : MeasurableSet (T r) := by
    simp only [T,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (((measurable_pi_apply i).comp measurable_fst).add (measurable_snd.const_mul _))
      measurable_const
  have he : ({ω | ∀ i, J (a i) ω ≤ g i + v} \ {ω | ∀ i, J (a i) ω ≤ g i + u}) =ᵐ[P]
      {ω | (W ω,J b ω) ∈ T v \ T u} := by
    filter_upwards [hr] with ω hω
    simp [T,hω]
  rw [measureReal_congr he]
  refine independent_diameter hW (eval_meas J b) hi hg ((ht v).diff (ht u))
    (div_nonneg (sub_nonneg.mpr huv) hk.le) ?_
  intro f z y hzy hz hy
  have hneg : ¬∀ i, f i + c i * z ≤ g i + u := hz.2
  obtain ⟨i,hi⟩ := not_forall.mp hneg
  have hi' : f i + c i * y ≤ g i + v := hy.1 i
  apply (le_div_iff₀ hk).mpr
  calc
    _ ≤ (y-z)*c i := mul_le_mul_of_nonneg_left (hs i) (sub_nonneg.mpr hzy)
    _ ≤ _ := by linarith [lt_of_not_ge hi]

#print axioms level_band
end
end KiwiLean.P4a.Isonormal

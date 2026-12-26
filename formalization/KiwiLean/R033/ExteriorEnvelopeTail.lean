import KiwiLean.R033.ExteriorEnvelope

/-! Fernique's theorem on the Brownian unit interval pays any fixed
exponential shell price on the auxiliary stationary path. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem exteriorEnvelope_mono (G : PathLaw stationary) {D E : ℝ} (le : D ≤ E) :
    exteriorEnvelope G D ⊆ exteriorEnvelope G E := by
  have side (σ) : exteriorSide G σ D ⊆ exteriorSide G σ E :=
    fun _ hz t ht => (hz t ht).trans (mul_le_mul_of_nonneg_left le (exp_pos _).le)
  exact Set.inter_subset_inter (side _) (side _)

theorem exteriorEnvelope_tail (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {a : ℝ} (ap : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ D : ℝ, 0 ≤ D →
      G.μ.real (exteriorEnvelope G D)ᶜ ≤ B * exp (-(a*D)) := by
  let : IsGaussian (F.μ.map (F.block 1)) := (F.block_law 1).isGaussian_map
  obtain ⟨b,bp,I⟩ := IsGaussian.exists_integrable_exp_sq (F.μ.map (F.block 1))
  have J : Integrable (fun w => exp (b*‖F.block 1 w‖^2)) F.μ :=
    (integrable_map_measure (by fun_prop) (F.block_measurable 1).aemeasurable).mp I
  let R := fun w => exp (a*‖F.block 1 w‖)
  have IR : Integrable R F.μ := by
    refine (J.const_mul (exp (a^2/(4*b)))).mono' ?_ (ae_of_all _ ?_)
    · exact ((F.block_measurable 1).norm.const_mul _).exp.aestronglyMeasurable
    intro w
    unfold R
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),←exp_add,exp_le_exp]
    apply (sub_le_iff_le_add).mp
    apply (le_div_iff₀ (by positivity : 0 < 4*b)).mpr
    nlinarith only [sq_nonneg (a-2*b*‖F.block 1 w‖)]
  let v := ∫ w, R w ∂F.μ
  have vp : 0 ≤ v := integral_nonneg (fun _ => (exp_pos _).le)
  refine ⟨2*v,by positivity,?_⟩
  intro D _
  let A := {w | ‖F.block 1 w‖ ≤ D}
  have ma : MeasurableSet A := measurableSet_le (F.block_measurable 1).norm measurable_const
  have price : F.μ.real Aᶜ ≤ v*exp (-(a*D)) := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (le_div_iff₀' (exp_pos _)).mpr
    have le : Aᶜ ⊆ {w | exp (a*D) ≤ R w} :=
      fun w hw => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hw) ap.le)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono le) (exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) IR _)
  have side (σ) (unit : σ*σ=1) : G.μ.real (exteriorSide G σ D)ᶜ ≤ F.μ.real Aᶜ := by
    rw [measureReal_compl (exteriorSide_meas ..),measureReal_compl ma,probReal_univ,probReal_univ]
    exact sub_le_sub_left (exteriorSide_lower F G unit D) _
  rw [exteriorEnvelope,compl_inter,show 2*v*exp (-(a*D)) =
    v*exp (-(a*D))+v*exp (-(a*D)) by ring]
  exact (measureReal_union_le ..).trans (add_le_add ((side 1 (by norm_num)).trans price)
    ((side (-1) (by norm_num)).trans price))

theorem exteriorEnvelope_summable (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {C : ℝ} (cp : 0 ≤ C) :
    Summable fun k : ℕ => G.μ.real (exteriorEnvelope G k)ᶜ * exp (C*((k:ℝ)+1)) := by
  obtain ⟨B,_,bound⟩ := exteriorEnvelope_tail F G (by positivity : 0 < C+1)
  have s := summable_geometric_of_lt_one (exp_pos (-1)).le (exp_lt_one_iff.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg measureReal_nonneg (exp_pos _).le)
    _ (s.mul_left (B * exp C))
  intro k
  apply (mul_le_mul_of_nonneg_right (bound k (Nat.cast_nonneg _)) (exp_pos _).le).trans_eq
  rw [← Real.exp_nat_mul,mul_assoc,mul_assoc,←exp_add,←exp_add]
  ring_nf

#print axioms exteriorEnvelope_tail
#print axioms exteriorEnvelope_summable
end KiwiLean.R033

import KiwiLean.P5d.GaussianLine

/-! A planar small-ball bound in arbitrary ambient dimension. Use
the independent scalar direction and one coordinate contrast which
annihilates the all-ones vector. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

theorem scalar_ball {v : ℝ≥0} (hv : 0 < v) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 v).real (Set.Icc (-r) r) ≤ (2 * (√(2*π*v))⁻¹) * r := by
  let A := Set.Icc (-r) r
  let c : ℝ := (√(2*π*v))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hm : IsFiniteMeasure (volume.restrict A) := by
    unfold A
    infer_instance
  have hi : ∫ x in A, gaussianPDFReal 0 v x ≤ ∫ _ in A, c := by
    refine integral_mono (integrable_gaussianPDFReal 0 v).integrableOn (integrable_const _) ?_
    intro x
    change c * exp (-(x-0)^2/(2*(v:ℝ))) ≤ c
    exact mul_le_of_le_one_right hc (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have he : ∫ _ in A, c = 2*c*r := by
    rw [setIntegral_const,smul_eq_mul,show A = Set.Icc (-r) r from rfl,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [Measure.real,gaussianReal_apply_eq_integral _ hv.ne',ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg 0 v))]
  exact hi.trans_eq he

variable {d : ℕ} {μ : Measure (VectorD d)}

theorem CenteredLaw.strip (h : CenteredLaw μ) (hf : FullLaw μ)
    (L : VectorD d →L[ℝ] ℝ) (hl : L ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      μ.real (L ⁻¹' Set.Icc (-(‖L‖*r)) (‖L‖*r)) ≤ C*r := by
  let v := (variance L μ).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (hf L hl)
  refine ⟨2*(√(2*π*v))⁻¹*‖L‖,by positivity,?_⟩
  intro r hr
  rw [← map_measureReal_apply L.continuous.measurable measurableSet_Icc,h.projection,
    mul_assoc (2*(√(2*π*v))⁻¹)]
  exact scalar_ball hv (by positivity)

theorem CenteredLaw.ball (h : CenteredLaw μ) (hf : FullLaw μ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → μ.real {x | ‖x‖ ≤ r} ≤ C*r^2 := by
  let _ : IsGaussian μ := h.gaussian
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let F : VectorD d →L[ℝ] ℝ := (ContinuousLinearMap.proj i : VectorD d →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj j : VectorD d →L[ℝ] ℝ)
  have he : F 1 = 0 := by simp [F]
  have hn : F ≠ 0 := by
    intro hz
    have hij : i ≠ j := by simp [i,j]
    have ha := DFunLike.congr_fun hz (fun k : Fin d ↦ if k = i then (1:ℝ) else 0)
    simp [F,hij.symm] at ha
  obtain ⟨U,hu⟩ := h.line hf (by omega)
  have hz : U ≠ 0 := by
    intro he'
    have hh := hu.unit
    rw [he'] at hh
    exact zero_ne_one (show (0:ℝ) = 1 from hh)
  have hi : IndepFun U F μ := by
    have he' : F ∘ residual U = F := by
      funext x
      rw [Function.comp_apply,residual_apply,map_sub,map_smul,he,smul_zero,sub_zero]
    have hi' := hu.indep.comp measurable_id F.continuous.measurable
    rw [Function.id_comp,he'] at hi'
    exact hi'
  obtain ⟨C,hC,h₁⟩ := h.strip hf U hz
  obtain ⟨D,hD,h₂⟩ := h.strip hf F hn
  refine ⟨C*D,by positivity,?_⟩
  intro r hr
  let A (L : VectorD d →L[ℝ] ℝ) := Set.Icc (-(‖L‖*r)) (‖L‖*r)
  have hs (L : VectorD d →L[ℝ] ℝ) {x : VectorD d} (hx : ‖x‖ ≤ r) : L x ∈ A L := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hs' : {x | ‖x‖ ≤ r} ⊆ U ⁻¹' A U ∩ F ⁻¹' A F :=
    fun _ hx ↦ ⟨hs U hx,hs F hx⟩
  refine (measureReal_mono hs' (measure_ne_top _ _)).trans ?_
  have hi' : μ.real (U ⁻¹' A U ∩ F ⁻¹' A F) =
      μ.real (U ⁻¹' A U) * μ.real (F ⁻¹' A F) := by
    rw [Measure.real,hi.measure_inter_preimage_eq_mul _ _ measurableSet_Icc measurableSet_Icc,
      ENNReal.toReal_mul]
    rfl
  rw [hi']
  exact (mul_le_mul (h₁ r hr) (h₂ r hr) measureReal_nonneg (by positivity)).trans_eq (by ring)

#print axioms CenteredLaw.ball
end
end KiwiLean.P5d

import KiwiLean.P4b.FBMProcess

/-! Gaussianity and exact second moments for the pathwise primitive.
The expectation/integration interchange is a Banach-valued expectation
of the sample path multiplied by an arbitrary square-integrable variable. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real
open scoped unitInterval
noncomputable section

variable {h : ℝ} (F : FBM h) {t x y : ℝ}

theorem area_law (ht : 0 < t) : HasGaussianLaw (fun ω ↦ F.area ω t) F.μ := by
  have he : (fun ω ↦ F.area ω t) = (areaCLM t t) ∘ (F.block t) :=
    funext fun ω ↦ (F.areaCLM_block ht ht.le le_rfl ω).symm
  rw [he]
  exact (F.block_law t).map _

theorem log_area_gaussian :
    IsGaussianProcess (fun s ω ↦ F.area ω (exp s)) F.μ where
  hasGaussianLaw J := by
    obtain ⟨M,hM⟩ := J.exists_le
    let L : C(I, ℝ) →L[ℝ] (J → ℝ) :=
      ContinuousLinearMap.pi fun s ↦ areaCLM (exp M) (exp s.val)
    have he : (fun ω ↦ J.restrict (fun s ↦ F.area ω (exp s))) = L ∘ F.block (exp M) := by
      funext ω s
      exact (F.areaCLM_block (exp_pos _) (exp_pos _).le
        (Real.exp_le_exp.mpr (hM s.val s.property)) ω).symm
    rw [he]
    exact (F.block_law _).map _

theorem area_weighted {Y : F.Ω → ℝ} (hy : MemLp Y 2 F.μ) (ht : 0 < t) :
    (∫ ω, Y ω * F.area ω t ∂F.μ) = ∫ s in (0:ℝ)..t, ∫ ω, Y ω * F.B s ω ∂F.μ := by
  let Z := fun ω ↦ Y ω • F.block t ω
  have hi : Integrable Z F.μ := memLp_one_iff_integrable.mp
    (hy.smul (F.block_law t).memLp_two)
  have he (ω : F.Ω) : Y ω * F.area ω t = areaCLM t t (Z ω) := by
    rw [← F.areaCLM_block ht ht.le le_rfl ω]
    exact (map_smul (areaCLM t t) (Y ω) (F.block t ω)).symm
  simp_rw [he]
  rw [(areaCLM t t).integral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.le] at hu
  dsimp only
  rw [ContinuousMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards with ω
  change Y ω * F.block t ω (rescale t u) = _
  rw [F.block_rescale ht hu.1 hu.2]

theorem area_centered (ht : 0 < t) : (∫ ω, F.area ω t ∂F.μ) = 0 := by
  have he := F.area_weighted (Y := fun _ ↦ 1) (memLp_const (1:ℝ)) ht
  simpa [F.centered] using he

theorem area_second (hh : 0 < h) (hx : 0 < x) (hxy : x ≤ y) :
    (∫ ω, F.area ω x * F.area ω y ∂F.μ) = areaCov h x y := by
  have hy := hx.trans_le hxy
  rw [← integrated_kernel hh hx.le hxy]
  simp_rw [mul_comm (F.area _ x) (F.area _ y)]
  rw [F.area_weighted (F.area_law hy).memLp_two hx]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hx.le] at hu
  simp_rw [mul_comm (F.area _ y) (F.B u _)]
  rw [F.area_weighted (F.gaussian.hasGaussianLaw_eval u).memLp_two hy]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hy.le] at hv
  exact F.second u v hu.1 hv.1

#print axioms log_area_gaussian
#print axioms area_second
end
end KiwiLean.P4b.FBM

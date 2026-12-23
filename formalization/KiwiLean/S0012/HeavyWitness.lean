import KiwiLean.S0012.PositiveStageEvent
import KiwiLean.S0012.AmbientExact
import KiwiLean.S0012.ExtendedSchedule
import KiwiLean.S0012.SiblingRatio

/-! The positive heavy-law endpoint on the actual unordered-tree schedule.
The lower bound concerns every full-mass Borel set; this does not assert
that the noisy measure is exact-dimensional. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem heavy_uniform_cones :
    ∀ᵐ T ∂gw offspring, ∀ v : Address, Legal T v →
      limitUniform baseMean T (addressCone v)=ENNReal.ofReal
        (popLimit baseMean (below T v)/(baseMean^v.length*popLimit baseMean T)) ∧
      Tendsto (fun n => (generation (below T v) n:ℝ)/(generation T (n+v.length):ℝ)) atTop
        (𝓝 (limitUniform baseMean T (addressCone v)).toReal) := by
  apply actual_uniform_cones offspring baseMean_gt_one offspringMean_actual
  · exact offspring_ge_two.mono (fun _ h=>le_trans (by decide : 1≤2) h)
  · refine ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun k : ℕ=>
        mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)))).mpr ?_⟩
    simpa only [Real.rpow_two] using offspring_log_moment (s:=(2:ℝ)) (by norm_num)

theorem heavy_leafless : ∀ᵐ T ∂gw offspring, Leafless T := by
  have H : ∀ᵐ T ∂gw offspring,∀ v : Address,2≤T v := ae_all_iff.mpr (fun v=>
    (measurePreserving_eval_infinitePi (fun _ : Address=>offspring) v).quasiMeasurePreserving.tendsto_ae offspring_ge_two)
  exact H.mono fun T h v _=>lt_of_lt_of_le (by decide : 0<2) (h v)

theorem ae_fixed_mass_lower (a : ℝ≥0) (ha : 0<a) (hb : (a:ℝ)<Real.log baseMean) :
    ∀ᵐ T ∂gw offspring,∀ B : Set BoundaryRay,MeasurableSet B→ polynomialSchedule.actualFlow T Bᶜ=0 → (a:ℝ≥0∞)≤dimH B := by
  apply ae_full_mass_lower_of_positive_routes polynomialSchedule.actualFlow polynomialSchedule.measurable_actualFlow_cone
    offspring offspring_ge_two a ha (actual_positive_goodTree (by exact_mod_cast ha) hb)
  · exact ae_of_all _ (fun T v hl=>(polynomialSchedule.actualFlow_legal_positive T v hl).ne')
  · intro T v B hB;exact polynomialSchedule.actualFlow_consistent T v hB

theorem ae_full_mass_dimension :
    ∀ᵐ T ∂gw offspring,∀ B : Set BoundaryRay,MeasurableSet B→ polynomialSchedule.actualFlow T Bᶜ=0 →
      ENNReal.ofReal (Real.log baseMean)≤dimH B := by
  let l:=Real.log baseMean
  have hl : 0<l:=log_baseMean_pos
  let a (n : ℕ) : ℝ≥0 := ⟨l*(1-1/((n:ℝ)+2)),mul_nonneg hl.le (sub_nonneg.mpr (by apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]))⟩
  have ha (n : ℕ):0<a n:=by change 0<l*(1-1/((n:ℝ)+2));exact mul_pos hl (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])))
  have hb (n : ℕ):(a n:ℝ)<l := by change l*(1-1/((n:ℝ)+2))<l;exact mul_lt_of_lt_one_right hl (by linarith [show 0<(1:ℝ)/((n:ℝ)+2) by positivity])
  have H (n : ℕ):=ae_fixed_mass_lower (a n) (ha n) (hb n)
  have hc : Tendsto (fun n=>(a n:ℝ)) atTop (𝓝 l) := by
    change Tendsto (fun n : ℕ=>l*(1-1/((n:ℝ)+2))) atTop (𝓝 l)
    have hr := clock_inv
    simpa only [clockSize,sub_zero,mul_one] using (tendsto_const_nhds (x:=(1:ℝ))).sub hr |>.const_mul l
  have hce : Tendsto (fun n=>(a n:ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal l)) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.tendsto_ofReal hc
  filter_upwards [ae_all_iff.mpr H] with T ht
  intro B hB hmu;exact le_of_tendsto' hce (fun n=>ht n B hB hmu)

theorem heavy_gw_witness :
    ∀ᵐ T ∂gw offspring, Leafless T ∧
      polynomialSchedule.extendedFlow T≠limitUniform baseMean T ∧
      polynomialSchedule.extendedFlow T (treeBoundary T)ᶜ=0 ∧
      dimH (treeBoundary T)=ENNReal.ofReal (Real.log baseMean) ∧
      (∀ B : Set BoundaryRay,MeasurableSet B→polynomialSchedule.extendedFlow T Bᶜ=0→
        ENNReal.ofReal (Real.log baseMean)≤dimH B) ∧
      ∀ v : Address,Legal T v→0<polynomialSchedule.extendedFlow T (addressCone v) := by
  have hA:=ae_dim_boundary_exact offspring baseMean baseMean_gt_one offspringMean_actual
  filter_upwards [heavy_leafless,polynomialSchedule.heavy_not_unif,ae_full_mass_dimension,hA] with T hl hn hf hd
  have hsu:=polynomialSchedule.actualFlow_supported T hl
  have hg:=hf (treeBoundary T) (measurable_treeBoundary T) hsu
  rw [polynomialSchedule.extendedFlow_leafless hl]
  exact ⟨hl,hn,hsu,le_antisymm hd hg,hf,polynomialSchedule.actualFlow_legal_positive T⟩

#print axioms heavy_uniform_cones
#print axioms ae_full_mass_dimension
#print axioms heavy_gw_witness
end
end KiwiLean.S0012

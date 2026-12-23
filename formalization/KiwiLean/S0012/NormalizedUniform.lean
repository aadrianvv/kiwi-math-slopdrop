import KiwiLean.S0012.InnovationJoin
import KiwiLean.S0012.PopulationL1
import KiwiLean.S0012.LimitUniform
import KiwiLean.S0012.ActualOffspringLaw

/-! The UNIF boundary law is the limit of actual descendant proportions
under a finite offspring logarithmic-square moment; this holds for the
heavy witness as well as for the finite-power-moment companion. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 1<m) (hν : offspringMean ν=ENNReal.ofReal m)

include hm hν in
theorem offspring_first_integral :
    Integrable (fun k : ℕ => (k:ℝ)) ν ∧ (∫ k : ℕ, (k:ℝ) ∂ν)=m := by
  have he : (∫⁻ k : ℕ, ENNReal.ofReal (k:ℝ) ∂ν)=ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_natCast,offspringMean] using hν
  have hn := ae_of_all ν (fun k : ℕ => Nat.cast_nonneg (α:=ℝ) k)
  have hi : Integrable (fun k : ℕ => (k:ℝ)) ν :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (he ▸ ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun k : ℕ => Nat.cast_nonneg k)) (by linarith)).mp he⟩

include hm hν in
theorem offspring_branches : ν (Set.Ici 2) ≠ 0 := by
  intro hn
  have ha : ∀ᵐ k : ℕ ∂ν, k ∉ Set.Ici 2 := ae_iff.mpr (by simpa using hn)
  obtain ⟨hi,he⟩ := offspring_first_integral ν hm hν
  have hle : (∫ k : ℕ,(k:ℝ) ∂ν) ≤ ∫ _k : ℕ,(1:ℝ) ∂ν := by
    apply integral_mono_ae hi (integrable_const 1)
    filter_upwards [ha] with k hk
    have h : k≤1 := by change ¬2≤k at hk; omega
    exact_mod_cast h
  simp only [he,integral_const,probReal_univ,one_smul] at hle
  linarith

include hm hν in
theorem normalized_population_law (hL : ∀ᵐ k ∂ν, 1 ≤ k)
    (hlog : Integrable (fun k : ℕ => (k:ℝ)*(Real.log (1+(k:ℝ)))^2) ν) :
    Integrable (popLimit m) (gw ν) ∧ (∫ T,popLimit m T ∂gw ν)=1 ∧
    ∀ᵐ T ∂gw ν, GoodPopulation m T ∧ ∀ v : Address,
      Tendsto (fun n => population m n (below T v)) atTop (𝓝 (popLimit m (below T v))) := by
  have hm' : 0<m := by linarith
  obtain ⟨hi,hMean⟩ := offspring_first_integral ν hm hν
  have hs := increments_summable_log_square ν hm hν hi hMean hlog
  obtain ⟨hc,hi,he⟩ := population_limit_of_summable_L1 ν hm' hν hs
  have hp := normalized_limit_positive ν hm' hν hs hL (offspring_branches ν hm hν)
  have ht := popLimit_smoothing ν m hc
  have allsub : ∀ᵐ T ∂gw ν, ∀ v : Address, Tendsto (fun n => population m n (below T v)) atTop (𝓝 (popLimit m (below T v))) :=
    ae_all_iff.mpr (fun v => (below_preserving ν v).quasiMeasurePreserving.tendsto_ae hc)
  have alls : ∀ᵐ T ∂gw ν, ∀ v : Address, popLimit m (below T v) =
      (∑ i∈Finset.range ((below T v) []),popLimit m (below (below T v) [i]))/m :=
    ae_all_iff.mpr (fun v => (below_preserving ν v).quasiMeasurePreserving.tendsto_ae ht)
  refine ⟨hi,he,?_⟩
  filter_upwards [allsub,alls,hp] with T H Q P
  exact ⟨fun v => ⟨P v,by simpa only [below_below,show (below T v) []=T v from by simp [below]] using Q v⟩,H⟩

include hm hν in
theorem actual_uniform_cones (hL : ∀ᵐ k ∂ν, 1≤k)
    (hlog : Integrable (fun k : ℕ => (k:ℝ)*(Real.log (1+(k:ℝ)))^2) ν) :
    ∀ᵐ T ∂gw ν, ∀ v : Address, Legal T v →
      limitUniform m T (addressCone v)=ENNReal.ofReal (popLimit m (below T v)/(m^v.length*popLimit m T)) ∧
      Tendsto (fun n => (generation (below T v) n:ℝ)/(generation T (n+v.length):ℝ)) atTop
        (𝓝 (limitUniform m T (addressCone v)).toReal) := by
  filter_upwards [(normalized_population_law ν hm hν hL hlog).2.2] with T hT
  intro v hv
  have hm' : 0<m := by linarith
  have hr : 0<popLimit m T := by simpa using (hT.1 []).1
  have hc := limitUniform_cone hm' hT.1 v hv
  refine ⟨hc,?_⟩
  rw [hc,ENNReal.toReal_ofReal (div_nonneg (hT.1 v).1.le (mul_nonneg (pow_nonneg hm'.le _) hr.le))]
  exact descendant_generation_proportion hm' v (by simpa using hT.2 []) (hT.2 v) hr

theorem heavy_population_law :
    Integrable (popLimit (5/2)) (gw offspring) ∧ (∫ T,popLimit (5/2) T ∂gw offspring)=1 ∧
    ∀ᵐ T ∂gw offspring, GoodPopulation (5/2) T ∧ ∀ v : Address,
      Tendsto (fun n => population (5/2) n (below T v)) atTop (𝓝 (popLimit (5/2) (below T v))) := by
  apply normalized_population_law offspring (by norm_num)
  · unfold offspringMean
    rw [offspring_mean, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  · exact offspring_ge_two.mono (fun _ h => le_trans (by decide : 1≤2) h)
  · refine ⟨Measurable.of_discrete.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun k : ℕ => mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)))).mpr ?_⟩
    simpa only [Real.rpow_two] using offspring_log_moment (s:=(2:ℝ)) (by norm_num)

#print axioms normalized_population_law
#print axioms actual_uniform_cones
#print axioms heavy_population_law
end
end KiwiLean.S0012

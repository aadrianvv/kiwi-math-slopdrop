import KiwiLean.S0012.HeavyWitness
import KiwiLean.S0012.SubtreeInvariance
import KiwiLean.S0012.ReindexExtension

/-! All qualifiers of the heavy Galton–Watson construction together:
actual offspring law, moments, genuine population UNIF, Borel natural
probabilities on every infinite rooted tree, positivity on every leafless
tree, and almost-sure full-mass dimension with almost-sure non-UNIF. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem heavy_positive_exact :
    (2<baseMean ∧ baseMean<3 ∧ offspringMean offspring=ENNReal.ofReal baseMean) ∧
    (∀ᵐ k ∂offspring, 2≤k) ∧
    (∀ s : ℝ,0≤s→(∫⁻ k,ENNReal.ofReal ((k:ℝ)*(Real.log (1+(k:ℝ)))^s) ∂offspring)<∞) ∧
    (∀ ε : ℝ,0<ε→(∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+ε)) ∂offspring)=∞) ∧
    (∀ B : Set BoundaryRay,MeasurableSet B→Measurable (fun T => polynomialSchedule.extendedFlow T B)) ∧
    (∀ T,InfiniteTree T→polynomialSchedule.extendedFlow T (treeBoundary T)ᶜ=0) ∧
    (∀ T v B,MeasurableSet B→polynomialSchedule.extendedFlow T (B∩addressCone v)=
      polynomialSchedule.extendedFlow T (addressCone v)*polynomialSchedule.extendedFlow (below T v) (prependRay v ⁻¹' B)) ∧
    (∀ T U φ,PresentsIso φ T U→InfiniteTree T→(polynomialSchedule.extendedFlow T).map (renameRay φ)=polynomialSchedule.extendedFlow U) ∧
    (∀ T,Leafless T→∀ v : Address,Legal T v→0<polynomialSchedule.extendedFlow T (addressCone v)) ∧
    (∀ᵐ T ∂gw offspring, Leafless T ∧ polynomialSchedule.extendedFlow T≠limitUniform baseMean T ∧
      polynomialSchedule.extendedFlow T (treeBoundary T)ᶜ=0 ∧
      dimH (treeBoundary T)=ENNReal.ofReal (Real.log baseMean) ∧
      ∀ B : Set BoundaryRay,MeasurableSet B→polynomialSchedule.extendedFlow T Bᶜ=0→
        ENNReal.ofReal (Real.log baseMean)≤dimH B) := by
  refine ⟨⟨by norm_num [baseMean],by norm_num [baseMean],offspringMean_actual⟩,offspring_ge_two,
    fun _ h=>offspring_log_moment h,fun _ h=>offspring_power_moment h,fun _ h=>polynomialSchedule.measurable_extendedFlow h,
    fun _ h=>polynomialSchedule.extendedFlow_supported h,fun T v _ h=>polynomialSchedule.extendedFlow_consistent T v h,
    fun _ _ _ h hI=>polynomialSchedule.extendedFlow_iso h hI,?_,?_⟩
  · intro T h v hv
    rw [polynomialSchedule.extendedFlow_leafless h];exact polynomialSchedule.actualFlow_legal_positive T v hv
  · exact heavy_gw_witness.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- Every rooted finite-child bijection, not just one already furnished
with an ambient permutation on the absent indices, transports the law. -/
theorem heavy_positive_natural {T U : Tree} (e : ChildIsomorphism T U) (h : InfiniteTree T) :
    (polynomialSchedule.extendedFlow T).map (renameRay e.reindex)=polynomialSchedule.extendedFlow U :=
  polynomialSchedule.extendedFlow_iso e.presents h

/-- The nonuniform law differs from the literal limit of normalized
descendant counts, simultaneously on a common probability-one set. -/
theorem heavy_distinct_with_counts :
    ∀ᵐ T ∂gw offspring, polynomialSchedule.extendedFlow T≠limitUniform baseMean T ∧
      ∀ v : Address, Legal T v →
      Tendsto (fun n => (generation (below T v) n:ℝ)/(generation T (n+v.length):ℝ)) atTop
        (𝓝 (limitUniform baseMean T (addressCone v)).toReal) := by
  filter_upwards [heavy_gw_witness,heavy_uniform_cones] with T h hu
  exact ⟨h.2.1,fun v hv=>(hu v hv).2⟩

/-- Upper Hausdorff dimension of a probability: infimum of dimensions
of measurable sets carrying the whole measure, not pointwise dimension. -/
def fullMassHausdorffDim (μ : Measure BoundaryRay) : ℝ≥0∞ :=
  sInf {d | ∃ B : Set BoundaryRay, MeasurableSet B ∧ μ Bᶜ = 0 ∧ dimH B = d}

theorem heavy_fullMassHausdorffDim :
    ∀ᵐ T ∂gw offspring, fullMassHausdorffDim (polynomialSchedule.extendedFlow T) =
      dimH (treeBoundary T) ∧ dimH (treeBoundary T) = ENNReal.ofReal (Real.log baseMean) := by
  filter_upwards [heavy_gw_witness] with T ht
  obtain ⟨_,_,hs,hd,hmin,_⟩:=ht
  refine ⟨le_antisymm ?_ ?_,hd⟩
  · exact sInf_le ⟨treeBoundary T,measurable_treeBoundary T,hs,rfl⟩
  · rw [hd];apply le_sInf
    rintro d ⟨B,hB,hμ,rfl⟩
    exact hmin B hB hμ

theorem heavy_positive_every_transition (T : Tree) (h : Leafless T) (v : Address)
    (hv : Legal T v) (i : ℕ) (hi : i<T v) :
    0 < polynomialSchedule.extendedFlow (below T v) (addressCone [i]) := by
  rw [polynomialSchedule.extendedFlow_leafless (leafless_below h v hv)]
  exact polynomialSchedule.actualFlow_legal_positive (below T v) [i] ⟨by simpa [below] using hi,trivial⟩

/-- Literal log-moment convention (the construction above proves the
slightly stronger log(1+N) integrability). -/
theorem heavy_all_log_moments {s : ℝ} (hs : 0≤s) :
    (∫⁻ k, ENNReal.ofReal ((k:ℝ)*(Real.log (k:ℝ))^s) ∂offspring)<∞ := by
  apply lt_of_le_of_lt (lintegral_mono ?_) (offspring_log_moment hs)
  intro k
  by_cases hk:k=0
  · subst k;simp
  have hp : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero hk
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_natCast_nonneg k)
    (Real.log_le_log hp (by linarith : (k:ℝ) ≤ 1+k)) hs) hp.le

#print axioms heavy_all_log_moments
#print axioms heavy_fullMassHausdorffDim
#print axioms heavy_positive_every_transition
#print axioms heavy_distinct_with_counts
#print axioms heavy_positive_natural
#print axioms heavy_positive_exact
end
end KiwiLean.S0012

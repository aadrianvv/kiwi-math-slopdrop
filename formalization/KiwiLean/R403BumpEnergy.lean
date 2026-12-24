import KiwiLean.R403BumpKernel

/-!
# R403: physical bump projection as an integral quadratic form

The L² inner product of the analysed coefficients equals the double
integral of the continuous kernel. At every physical pair at most one
summand survives, so the finite coefficient sums have one common
integrable majorant on L¹∩L².
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal lp ComplexInnerProductSpace Real ComplexConjugate Classical
noncomputable section
namespace KiwiLean.R403.Transfer

local notation "adj" => ContinuousLinearMap.adjoint

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {b : ι → E → ℂ} {C : ℝ} {u : E → ℂ}
    {J : ℓ²(ι, ℂ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E)}
    {g : Lp ℂ 2 (volume : Measure E)}

def quadratic (q : E × E → ℂ) (u : E → ℂ) :=
  RCLike.re (∫ z, conj (u z.1) * q z * u z.2)

lemma impulse_analysis (hj : ∀ i, ⇑(J (impulse i)) =ᵐ[volume] b i)
    (hg : ⇑g =ᵐ[volume] u) (i : ι) :
    (adj J.toContinuousLinearMap g) i = ∫ v, conj (b i v) * u v := by
  have he : ⟪impulse i, adj J.toContinuousLinearMap g⟫ =
      (adj J.toContinuousLinearMap g) i := by
    rw [impulse, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  rw [← he, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hj i, hg] with v h₁ h₂
  change ⟪J (impulse i) v, g v⟫ = _
  rw [RCLike.inner_apply, h₁, h₂, mul_comm]

lemma Rows.energy [Countable ι] (h : Rows b) (hb : ∀ i v, ‖b i v‖ ≤ C)
    (hc : ∀ i, Continuous (b i)) (hj : ∀ i, ⇑(J (impulse i)) =ᵐ[volume] b i)
    (hu : Integrable u) (hg : ⇑g =ᵐ[volume] u) :
    ‖Angle.imageProjection J g‖ ^ 2 = quadratic (physical b) u := by
  let A := adj J.toContinuousLinearMap g
  let F (i : ι) (v : E) := conj (b i v) * u v
  let G (i : ι) (z : E × E) := conj (F i z.1) * F i z.2
  have hi (i : ι) : Integrable (F i) := by
    have hc' : Continuous (fun v ↦ conj (b i v)) := Complex.continuous_conj.comp (hc i)
    refine (hu.norm.const_mul C).mono' (hc'.aestronglyMeasurable.mul
      hu.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    simp only [F, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  have hg' (i : ι) : Integrable (G i) := by
    have hconj : Integrable (fun v ↦ conj (F i v)) :=
      (hi i).norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable (hi i).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ (Complex.norm_conj _).le)
    exact hconj.mul_prod (hi i)
  have he (i : ι) : (∫ z, G i z) = ⟪A i, A i⟫ := by
    unfold G
    rw [Measure.volume_eq_prod E E, integral_prod_mul (fun v ↦ conj (F i v)) (F i),
      integral_conj, RCLike.inner_apply, mul_comm]
    simp only [A, impulse_analysis hj hg, F]
  have hs : Tendsto (fun s : Finset ι ↦ ∫ z, ∑ i ∈ s, G i z) atTop (𝓝 ⟪A,A⟫) := by
    simp_rw [fun s ↦ integral_finsetSum s (fun i _ ↦ hg' i), he]
    exact lp.hasSum_inner A A
  have hp (s : Finset ι) (z : E × E) :
      ∑ i ∈ s, G i z = conj (u z.1) * (∑ i ∈ s, b i z.1 * conj (b i z.2)) * u z.2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [G, F, map_mul, starRingEnd_self_apply]
    ring
  have ht : Tendsto (fun s : Finset ι ↦ ∫ z, ∑ i ∈ s, G i z) atTop
      (𝓝 (∫ z, conj (u z.1) * physical b z * u z.2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : E × E ↦ ‖u z.1‖ * ‖u z.2‖ * C ^ 2) ?_ ?_
      ((hu.norm.mul_prod hu.norm).mul_const _) ?_
    · exact Eventually.of_forall fun s ↦ (integrable_finsetSum s (fun i _ ↦ hg' i)).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ Eventually.of_forall fun ⟨v,w⟩ ↦ ?_
      dsimp only
      rw [hp, norm_mul, norm_mul, Complex.norm_conj, mul_right_comm (‖u v‖)]
      rcases h.finite_or_zero s v w with hs' | hs'
      · rw [hs']
        exact mul_le_mul_of_nonneg_left (h.bound hb v w) (by positivity)
      · rw [hs', norm_zero, mul_zero]
        positivity
    · refine Eventually.of_forall fun ⟨v,w⟩ ↦ ?_
      simp only [hp]
      exact ((tendsto_const_nhds (x := conj (u v))).mul
        (h.partial_limit v w)).mul (tendsto_const_nhds (x := u w))
  change ‖J A‖ ^ 2 = _
  rw [J.norm_map, quadratic, ← tendsto_nhds_unique hs ht, inner_self_eq_norm_sq]

#print axioms Rows.energy

end KiwiLean.R403.Transfer

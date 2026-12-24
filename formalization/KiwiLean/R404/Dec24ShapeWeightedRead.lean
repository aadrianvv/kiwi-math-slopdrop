import KiwiLean.R404.Dec24ShapeTupleFourier

/-! R404 / K1613, §2 (2), after summing the deterministic site tuples.
A signed or complex spatial test can correlate arbitrarily with crystal
membership: the right-hand weight uses the same membership on the same
record, with absolute coefficients. The cost of the shortage is therefore
not multiplied by the number of grid tuples. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular
def shapePoly {𝕜 : Type*} [AddCommMonoid 𝕜] {m : ℕ} (L : Finset (Fin m → Site))
    (w : (Fin m → Site) → 𝕜) (ω : Config) : 𝕜 :=
  ∑ x ∈ L, (jointOrigin x).indicator (fun _ => w x) ω

theorem weighted_marked_integral {𝕜 : Type*} [RCLike 𝕜] {μ : Measure Config}
    {m : ℕ} (L : Finset (Fin m → Site)) (w : (Fin m → Site) → 𝕜) (E : Set Config)
    (f : Config → 𝕜) (hi : Integrable f μ) :
    (∫ ω in E, shapePoly L w ω * f ω ∂μ) =
      ∑ x ∈ L, w x * ∫ ω in E ∩ jointOrigin x, f ω ∂μ := by
  let F (x : Fin m → Site) := (jointOrigin x).indicator (fun ω => w x * f ω)
  have terms (ω : Config) : shapePoly L w ω * f ω = ∑ x ∈ L, F x ω := by
    rw [shapePoly,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hw : ω ∈ jointOrigin x <;> simp [F,hw]
  simp_rw [terms]
  rw [integral_finsetSum L (fun x _ => ((hi.const_mul (w x)).indicator (measurableSet_jointOrigin x)).integrableOn)]
  apply Finset.sum_congr rfl
  intro x _
  change (∫ ω in E, (jointOrigin x).indicator (fun ω => w x * f ω) ω ∂μ) = _
  rw [setIntegral_indicator (measurableSet_jointOrigin x),integral_const_mul]

namespace ReservoirGeometry
variable {ι : Type*} (G : ReservoirGeometry ι)

theorem weighted_record_phase_bound (p : Set.Icc (0:ℝ) 1) {E : Set Config}
    (hE : MeasurableSet E) (hes : ∀ ω ∈ E, ∀ ω', Set.EqOn ω ω' G.exterior → ω' ∈ E)
    (hop : ∀ ω ∈ E, G.BoundariesOpen ω) (hfin : ∀ ω ∈ E, (originCluster ω).Finite)
    (A : Finset ι) (ha : ∀ ω ∈ E, ∀ i ∈ A, G.Attached ω i)
    (bf : ∀ i ∈ A, (G.interior i).Finite)
    {m : ℕ} (L : Finset (Fin m → Site)) (w : (Fin m → Site) → ℂ) (θ : ℝ)
    {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (gap : ∀ i ∈ A, ‖∫ z, latticePhase θ (G.wiredMass i z) ∂G.interiorLaw i p‖ ≤ a) :
    ‖∫ ω in E, shapePoly L w ω * latticePhase θ (clusterVolume ω).toNat ∂siteLaw p‖
      ≤ (∫ ω in E, shapePoly L (fun x => ‖w x‖) ω ∂siteLaw p) * a^(A.card-m) := by
  let φ (ω : Config) := latticePhase θ (clusterVolume ω).toNat
  have hp := integrable_latticePhase ((measurable_of_countable ENat.toNat).comp measurable_clusterVolume) θ
    (μ := siteLaw p)
  have wt := weighted_marked_integral L (fun x => ‖w x‖) E (fun _ => (1:ℝ)) (integrable_const 1 (μ := siteLaw p))
  simp only [mul_one,setIntegral_const,smul_eq_mul] at wt
  change ‖∫ ω in E, shapePoly L w ω * φ ω ∂siteLaw p‖ ≤ _
  rw [weighted_marked_integral L w E φ hp,wt,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (G.marked_tuple_phase_bound p hE hes hop hfin A ha bf x θ a0 a1 gap)
    (norm_nonneg _)

#print axioms weighted_record_phase_bound
end ReservoirGeometry
end KiwiLean.R404.Triangular

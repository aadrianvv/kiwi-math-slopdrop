import KiwiLean.R404.Dec24ShapeStablePhase

/-! R404 / K1613, the site-tuple form of §2 (2) on one exterior
record, with the original wired phase gaps. Revealing even every
interior that contains a mark costs at most m factors, and the
probability on the right is the actual probability of joint membership.
The unmarked exterior event is not replaced by a tuple-dependent
shortage event. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry
variable {ι : Type*} (G : ReservoirGeometry ι)

theorem marked_tuple_phase_bound (p : Set.Icc (0:ℝ) 1) {E : Set Config}
    (hE : MeasurableSet E) (hes : ∀ ω ∈ E, ∀ ω', Set.EqOn ω ω' G.exterior → ω' ∈ E)
    (hop : ∀ ω ∈ E, G.BoundariesOpen ω) (hfin : ∀ ω ∈ E, (originCluster ω).Finite)
    (A : Finset ι) (ha : ∀ ω ∈ E, ∀ i ∈ A, G.Attached ω i)
    (bf : ∀ i ∈ A, (G.interior i).Finite)
    {m : ℕ} (x : Fin m → Site) (θ : ℝ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (gap : ∀ i ∈ A, ‖∫ z, latticePhase θ (G.wiredMass i z) ∂G.interiorLaw i p‖ ≤ q) :
    ‖∫ ω in E ∩ jointOrigin x, latticePhase θ (clusterVolume ω).toNat ∂siteLaw p‖
      ≤ (siteLaw p).real (E ∩ jointOrigin x) * q^(A.card-m) := by
  let U := G.retain A x
  let H := G.sublayout U
  let S := G.markedRecord E A x
  let μ := siteLaw p
  let Φ (ω : Config) := latticePhase θ (clusterVolume ω).toNat
  have sm (b : ℕ) : MeasurableSet (S b) := G.measurable_markedRecord hE A x b
  have hd : Pairwise (Disjoint on S) := G.markedRecord_disjoint E A x
  have cov : (⋃ b : ℕ, S b) = E ∩ jointOrigin x := G.markedRecord_covers E A x
  have hI : Integrable Φ μ := integrable_latticePhase
    ((measurable_of_countable ENat.toNat).comp measurable_clusterVolume) θ
  have sumW : HasSum (fun b => μ.real (S b)) (μ.real (E ∩ jointOrigin x)) := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,cov] using!
      (hasSum_integral_iUnion (μ := μ) (f := fun _ => (1:ℝ)) sm hd (integrable_const 1))
  have sumI : HasSum (fun b => ∫ ω in S b, Φ ω ∂μ) (∫ ω in E ∩ jointOrigin x, Φ ω ∂μ) := by
    simpa only [cov] using (hasSum_integral_iUnion sm hd (hI.integrableOn (s := ⋃ b, S b)))
  have hb (b : ℕ) : ‖∫ ω in S b, Φ ω ∂μ‖ ≤ μ.real (S b) * q^(A.card-m) := by
    have sb : H.stableOutside (S b) :=
      fun _ hw _ he => G.markedRecord_stable A x b hop hes hw he
    have hp := H.exact_stable_phase p (sm b) sb
      (fun i => bf i.val (Finset.mem_filter.mp i.property).1) b
      (fun _ hw => G.mass_on_markedRecord A x b hop hfin ha hw) θ
    change ‖∫ ω in S b, latticePhase θ (clusterVolume ω).toNat ∂siteLaw p‖ ≤ _
    rw [hp]
    simp only [norm_smul,norm_mul,norm_latticePhase,one_mul,
      Real.norm_of_nonneg (show 0 ≤ (siteLaw p).real (S b) from measureReal_nonneg)]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    rw [Complex.norm_prod]
    calc
      _ ≤ ∏ _i : ↥U, q := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => gap i.val (Finset.mem_filter.mp i.property).1)
      _ = q^U.card := by simp
      _ ≤ _ := pow_le_pow_of_le_one q0 q1 (G.lost_le_marks A x)
  have summ := sumW.summable.mul_right (q^(A.card-m))
  have mnorm := summ.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  change ‖∫ ω in E ∩ jointOrigin x, Φ ω ∂μ‖ ≤ _
  rw [← sumI.tsum_eq]
  refine (norm_tsum_le_tsum_norm mnorm).trans ((mnorm.tsum_le_tsum hb summ).trans_eq ?_)
  rw [tsum_mul_right,sumW.tsum_eq]

#print axioms marked_tuple_phase_bound
end KiwiLean.R404.Triangular.ReservoirGeometry

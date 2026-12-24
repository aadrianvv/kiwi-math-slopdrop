import KiwiLean.R192.StableAtomicPolarVolume

/-! # Exact primal and polar volumes for the same atomic stable matrix law -/

namespace KiwiLean.R192.StableAtomicVolumes

open Matrix MeasureTheory Module Set
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicPolarSupport
  KiwiLean.R192.AtomicGradientChangeOfVariables KiwiLean.R192.AtomicPolarChangeOfVariables
  KiwiLean.R192.AtomicPolarHomogeneity KiwiLean.R192.GaussianLaplaceMixture
  KiwiLean.R192.HomogeneousVolumeIntegral KiwiLean.R192.StableAtomicPolarVolume
  KiwiLean.R192.StableAtomicMatrix KiwiLean.R192.PositiveStableLaw
open scoped ENNReal InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem atomic_laplace (a : ι → Euclidean n) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (x : Euclidean n) :
    (∫ s : ι → ℝ, Real.exp (-(GaussianQuadraticIntegral.quadratic (atomicMatrix a s) x))
      ∂Measure.pi (fun _ => stableLaw α)) = Real.exp (-(potential (2 * α) a x)) := by
  simp_rw [atomicMatrix_quadratic, ← Finset.sum_neg_distrib, Real.exp_sum,
    mul_comm _ (⟪_, _⟫_ℝ ^ (2 : ℕ))]
  rw [integral_fintype_prod_eq_prod (fun i s => Real.exp (-(⟪a i, x⟫_ℝ ^ 2 * s)))]
  simp_rw [stableLaw_laplace hα hα₁ (sq_nonneg _), ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  unfold potential
  apply Finset.sum_congr rfl
  intro i _
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

theorem stable_atomic_primal_volume [Nonempty (Fin n)] (a : ι → Euclidean n)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / (2 * α))) *
      volume {x : Euclidean n | potential (2 * α) a x < 1} =
    ∫⁻ s : ι → ℝ, ENNReal.ofReal
      (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α) := by
  have hp : 0 < 2 * α := by positivity
  have hm := lintegral_exp_neg_homogeneous hp (potential (2 * α) a)
    (AtomicGradientSurjective.continuous_potential hp.le a).measurable
    (potential_nonneg (2 * α) a) (fun c x hc => potential_smul (2 * α) a hc x)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hm
  rw [← hm]
  have hpd : ∀ᵐ s : ι → ℝ ∂Measure.pi (fun _ => stableLaw α), (atomicMatrix a s).PosDef := by
    filter_upwards [stable_atomic_aepos (ι := ι) hα hα₁] with s hs
    exact atomicMatrix_posDef a s hs (coordinate_range_span a span)
  exact gaussian_tonelli_of_laplace (Measure.pi (fun _ : ι => stableLaw α)) (atomicMatrix a)
    (measurable_atomicMatrix a) hpd _ (atomic_laplace a hα hα₁)

set_option maxHeartbeats 850000 in
theorem stable_atomic_polar_volume [Nonempty (Fin n)] [Nonempty ι] [DecidableEq ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hp : 1 < 2 * α) :
    let p := 2 * α
    let q := p / (p - 1)
    ENNReal.ofReal (p ^ n * Real.Gamma (1 + (n : ℝ) / q)) *
      volume {x : Euclidean n | polarPotential p a x < 1} =
    ENNReal.ofReal ((p * (p - 1) / α) ^ n) *
      ∫⁻ s : ι → ℝ, ENNReal.ofReal
        (Real.pi ^ ((n : ℝ) / 2) * Real.sqrt (atomicMatrix a s).det)
          ∂Measure.pi (fun _ => stableLaw α) := by
  intro p q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hpq : 0 < p ^ q := Real.rpow_pos_of_pos hp0 _
  obtain ⟨R, hR⟩ := exists_ballGauge_bound hp0 a span
  let G (x : Euclidean n) := polarPotential p a x / p ^ q
  have hK : (ballGauge p a).Nonempty := by
    refine ⟨0, ?_⟩
    simp [ballGauge, potential, Real.zero_rpow hp0.ne']
  have hm : Measurable (polarPotential p a) :=
    (polarGauge_lipschitz_of_bound p a hR hK).continuous.measurable.pow_const _
  have hnn (x : Euclidean n) : 0 ≤ polarPotential p a x :=
    Real.rpow_nonneg (polarGauge_nonneg_of_bound hp0 a hR x) _
  have hh (r : ℝ) (x : Euclidean n) (hr : 0 < r) :
      polarPotential p a (r • x) = r ^ q * polarPotential p a x := by
    unfold polarPotential
    rw [polarGauge_smul_of_bound hp0 a hR hr,
      Real.mul_rpow hr.le (polarGauge_nonneg_of_bound hp0 a hR x)]
  have hx := lintegral_exp_neg_homogeneous hq (F := G) (hm.div_const _) (fun x => div_nonneg (hnn x) hpq.le)
    (fun r x hr => by unfold G; rw [hh r x hr, mul_div_assoc])
  have hset : {x | G x < 1} = {x | polarPotential p a x < p ^ q} := by
    ext x
    change (polarPotential p a x / p ^ q < 1) ↔ _
    rw [div_lt_iff₀ hpq, one_mul]
    rfl
  rw [hset, volume_strict_sublevel hq hpq (polarPotential p a) hh, finrank_euclideanSpace,
    Fintype.card_fin] at hx
  have hscale : (p ^ q) ^ ((n : ℝ) / q) = p ^ n := by
    rw [← Real.rpow_mul hp0.le, mul_div_left_comm, div_self hq.ne', mul_one, Real.rpow_natCast]
  rw [hscale, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.Gamma _)),
    ← ENNReal.ofReal_mul (pow_nonneg hp0.le _)] at hx
  rw [← hx]
  exact polar_scaled_integral a nonzero span hα hα₁ hp

end
end KiwiLean.R192.StableAtomicVolumes

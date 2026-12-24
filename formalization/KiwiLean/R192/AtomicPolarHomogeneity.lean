module

public import KiwiLean.R192.AtomicPolarChangeOfVariables
public import KiwiLean.R192.HomogeneousVolumeIntegral

@[expose] public section

/-! # The actual polar potential is continuous and homogeneous -/

namespace KiwiLean.R192.AtomicPolarHomogeneity

open Matrix MeasureTheory Set Metric
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicPolarSupport
  KiwiLean.R192.AtomicGradientSurjective KiwiLean.R192.AtomicGradientChangeOfVariables
  KiwiLean.R192.AtomicPolarChangeOfVariables KiwiLean.R192.HomogeneousVolumeIntegral
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

def ballGauge (p : ℝ) (a : ι → Vec n) : Set (Vec n) := {z | potential p a z ≤ 1}

omit [Fintype ι] in
private theorem supp_bound {K : Set (Vec n)} {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (y : Vec n) : BddAbove ((fun z => ⟪y, z⟫_ℝ) '' K) := by
  refine ⟨‖y‖ * R, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (real_inner_le_norm y z).trans (mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg _))

theorem polarGauge_lipschitz_of_bound (p : ℝ) (a : ι → Vec n) {R : ℝ≥0}
    (hR : ∀ z ∈ ballGauge p a, ‖z‖ ≤ R) (ne : (ballGauge p a).Nonempty) :
    LipschitzWith R (polarGauge p a) := by
  have up (u v : Vec n) :
      polarGauge p a u - polarGauge p a v ≤ (R : ℝ) * ‖u - v‖ := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le (ne.image _)
    rintro _ ⟨z, hz, rfl⟩
    have hv : ⟪v, z⟫_ℝ ≤ polarGauge p a v :=
      le_csSup (supp_bound hR v) ⟨z, hz, rfl⟩
    have he : ⟪u, z⟫_ℝ - ⟪v, z⟫_ℝ ≤ (R : ℝ) * ‖u - v‖ := by
      rw [← inner_sub_left, mul_comm]
      exact (real_inner_le_norm (u - v) z).trans
        (mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg _))
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  refine ⟨?_, up u v⟩
  have h := up v u
  rw [norm_sub_rev] at h
  linarith only [h]

private theorem zero_ball {p : ℝ} (hp : 0 < p) (a : ι → Vec n) : (0 : Vec n) ∈ ballGauge p a := by
  simp [ballGauge, potential, Real.zero_rpow hp.ne']

theorem polarGauge_nonneg_of_bound {p : ℝ} (hp : 0 < p) (a : ι → Vec n)
    {R : ℝ} (hR : ∀ z ∈ ballGauge p a, ‖z‖ ≤ R) (y : Vec n) : 0 ≤ polarGauge p a y := by
  apply le_csSup (supp_bound hR y)
  exact ⟨0, zero_ball hp a, by simp⟩

theorem polarGauge_smul_of_bound {p : ℝ} (hp : 0 < p) (a : ι → Vec n)
    {R : ℝ} (hR : ∀ z ∈ ballGauge p a, ‖z‖ ≤ R) {c : ℝ} (hc : 0 < c) (y : Vec n) :
    polarGauge p a (c • y) = c * polarGauge p a y := by
  have ne : (ballGauge p a).Nonempty := ⟨0, zero_ball hp a⟩
  apply le_antisymm
  · apply csSup_le (ne.image _)
    rintro _ ⟨z, hz, rfl⟩
    change ⟪c • y, z⟫_ℝ ≤ _
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_csSup (supp_bound hR y) ⟨z, hz, rfl⟩) hc.le
  · have hh : polarGauge p a y ≤ polarGauge p a (c • y) / c := by
      apply csSup_le (ne.image _)
      rintro _ ⟨z, hz, rfl⟩
      apply (le_div_iff₀ hc).mpr
      have hz' : ⟪c • y, z⟫_ℝ ≤ polarGauge p a (c • y) :=
        le_csSup (supp_bound hR (c • y)) ⟨z, hz, rfl⟩
      simpa only [real_inner_smul_left, mul_comm] using hz'
    exact (mul_comm c _).trans_le ((le_div_iff₀ hc).mp hh)

theorem exists_ballGauge_bound [Nonempty (Fin n)] {p : ℝ} (hp : 0 < p)
    (a : ι → Vec n) (span : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ R : ℝ≥0, ∀ z ∈ ballGauge p a, ‖z‖ ≤ R := by
  obtain ⟨c, hc, hb⟩ := exists_potential_lower_bound hp a span
  let R : ℝ≥0 := ⟨(1 / c) ^ (1 / p), Real.rpow_nonneg (one_div_nonneg.mpr hc.le) _⟩
  refine ⟨R, fun z hz => ?_⟩
  have hpow : ‖z‖ ^ p ≤ 1 / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using (hb z).trans hz
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow
    (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

theorem polar_volume_factor [Nonempty (Fin n)] {p : ℝ} (hp : 1 < p) (a : ι → Vec n)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    (∫⁻ y : Vec n, ENNReal.ofReal (Real.exp (-(polarPotential p a y)))) =
      ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / (p / (p - 1)))) *
        volume {y | polarPotential p a y < 1} := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨R, hR⟩ := exists_ballGauge_bound hp0 a span
  have ne : (ballGauge p a).Nonempty := ⟨0, zero_ball hp0 a⟩
  have hm : Measurable (polarPotential p a) :=
    (polarGauge_lipschitz_of_bound p a hR ne).continuous.measurable.pow_const _
  have hn (y : Vec n) : 0 ≤ polarPotential p a y :=
    Real.rpow_nonneg (polarGauge_nonneg_of_bound hp0 a hR y) _
  have hh (c : ℝ) (y : Vec n) (hc : 0 < c) :
      polarPotential p a (c • y) = c ^ (p / (p - 1)) * polarPotential p a y := by
    unfold polarPotential
    rw [polarGauge_smul_of_bound hp0 a hR hc,
      Real.mul_rpow hc.le (polarGauge_nonneg_of_bound hp0 a hR y)]
  have he := lintegral_exp_neg_homogeneous (div_pos hp0 (sub_pos.mpr hp)) (polarPotential p a) hm hn hh
  rwa [finrank_euclideanSpace, Fintype.card_fin] at he

end
end KiwiLean.R192.AtomicPolarHomogeneity

module

public import KiwiLean.R192.AtomicGaugeDerivatives
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! # Exact polar support at the gradient of the atomic potential -/

namespace KiwiLean.R192.AtomicPolarSupport

open AtomicGaugeDerivatives Set
open scoped InnerProductSpace BigOperators
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

theorem potential_nonneg (p : ℝ) (a : ι → E) (x : E) : 0 ≤ potential p a x :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem potential_smul (p : ℝ) (a : ι → E) {c : ℝ} (hc : 0 < c) (x : E) :
    potential p a (c • x) = c ^ p * potential p a x := by
  simp_rw [potential, real_inner_smul_right, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _), Finset.mul_sum]

theorem abs_response {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |response p t| = p * |t| ^ (p - 1) := by
  by_cases ht : t = 0
  · subst t
    simp [response, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hp))]
  · have h : |t| ^ (p - 2) * |t| = |t| ^ (p - 1) := by
      rw [← Real.rpow_add_one (abs_ne_zero.mpr ht)]
      congr 1
      ring
    rw [response, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hp),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc, h]

theorem response_mul_self {p : ℝ} (hp : 1 < p) (t : ℝ) :
    response p t * t = p * |t| ^ p := by
  by_cases ht : t = 0
  · subst t
    simp [response, Real.zero_rpow (zero_lt_one.trans hp).ne']
  · unfold response
    rw [mul_assoc, mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast,
      ← Real.rpow_add (abs_pos.mpr ht)]
    congr 2
    ring

theorem gradient_pair_self {p : ℝ} (hp : 1 < p) (a : ι → E) (x : E) :
    ⟪gradient p a x, x⟫_ℝ = p * potential p a x := by
  simp_rw [gradient, sum_inner, real_inner_smul_left, response_mul_self hp, potential, Finset.mul_sum]

theorem gradient_pair_le {p : ℝ} (hp : 1 < p) (a : ι → E) (x y : E) :
    ⟪gradient p a x, y⟫_ℝ ≤ p * (potential p a x) ^ ((p - 1) / p) *
      (potential p a y) ^ (1 / p) := by
  let q := Real.conjExponent p
  have hq : Real.HolderConjugate q p := (Real.HolderConjugate.conjExponent hp).symm
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : (p - 1) * q = p := by
    change (p - 1) * (p / (p - 1)) = _
    field_simp
  have hiq : 1 / q = (p - 1) / p := by
    change 1 / (p / (p - 1)) = _
    field_simp
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => |⟪a i, x⟫_ℝ| ^ (p - 1)) (g := fun i => |⟪a i, y⟫_ℝ|)
    hq (by intros; positivity) (by intros; positivity)
  simp_rw [← Real.rpow_mul (abs_nonneg _), hm, hiq] at h
  have hpull := mul_le_mul_of_nonneg_left h hp0.le
  calc
    _ = ∑ i, response p ⟪a i, x⟫_ℝ * ⟪a i, y⟫_ℝ := by
      simp only [gradient, sum_inner, real_inner_smul_left]
    _ ≤ ∑ i, |response p ⟪a i, x⟫_ℝ| * |⟪a i, y⟫_ℝ| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← abs_mul]
      exact le_abs_self _
    _ = p * (∑ i, |⟪a i, x⟫_ℝ| ^ (p - 1) * |⟪a i, y⟫_ℝ|) := by
      simp_rw [abs_response hp, mul_assoc, ← Finset.mul_sum]
    _ ≤ _ := by simpa only [potential, mul_assoc] using hpull

/-- The supremum of the gradient's pairing on the actual unit gauge ball
is attained at the radial rescaling of x. This is the polar norm identity. -/
theorem gradient_polar_support {p : ℝ} (hp : 1 < p) (a : ι → E) (x : E)
    (hx : 0 < potential p a x) :
    IsGreatest ((fun y => ⟪gradient p a x, y⟫_ℝ) '' {y : E | potential p a y ≤ 1})
      (p * (potential p a x) ^ ((p - 1) / p)) := by
  let f := potential p a x
  have hp0 : 0 < p := zero_lt_one.trans hp
  let c : ℝ := f ^ (-1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos hx _
  have hcap : c ^ p = f⁻¹ := by
    unfold c
    rw [← Real.rpow_mul hx.le, div_mul_cancel₀ _ hp0.ne', Real.rpow_neg_one]
  have hp' : c * f = f ^ ((p - 1) / p) := by
    unfold c
    rw [← Real.rpow_add_one hx.ne']
    congr 1
    field_simp
    ring
  constructor
  · refine ⟨c • x, ?_, ?_⟩
    · change potential p a (c • x) ≤ 1
      rw [potential_smul p a hc, hcap, inv_mul_cancel₀ hx.ne']
    · change ⟪gradient p a x, c • x⟫_ℝ = _
      rw [real_inner_smul_right, gradient_pair_self hp]
      change c * (p * f) = p * f ^ ((p - 1) / p)
      rw [mul_left_comm, hp']
  · rintro _ ⟨y, hy, rfl⟩
    apply (gradient_pair_le hp a x y).trans
    have hroot : potential p a y ^ (1 / p) ≤ 1 := by
      exact Real.rpow_le_one (potential_nonneg p a y) hy (one_div_nonneg.mpr hp0.le)
    exact mul_le_of_le_one_right (by positivity) hroot

end
end KiwiLean.R192.AtomicPolarSupport

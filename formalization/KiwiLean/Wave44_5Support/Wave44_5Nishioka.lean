module

public import KiwiLean.Wave44_5Support.Wave44_5NoAlgebraicRelation
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

open scoped BigOperators Topology Polynomial
open Filter Set Polynomial
namespace KiwiLean.Wave44_5

/-- Scalar affine form of Nishioka specialization, obtained by applying
Theorem 1 to the two-component system (1,f). It is an explicit external
published input. Rational coefficients and polynomial affine factors
are a restriction of the usual hypotheses. -/
def NishiokaAffine : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℕ → ℚ) (A B : ℚ[X]),
    AnalyticAt ℂ f 0 →
    (f =ᶠ[𝓝 (0:ℂ)] fun z => ∑' n, (c n : ℂ)*z^n) →
    MeromorphicOn f {z | ‖z‖ < 1} →
    (∀ᶠ z in 𝓝 (0:ℂ), f (z^2) = aeval z A * f z + aeval z B) →
    (∀ (d : ℕ) (p : ℕ → ℂ[X]), p d ≠ 0 →
      ¬ (∀ᶠ z in 𝓝 (0:ℂ), ∑ i ∈ Finset.range (d+1), (p i).eval z * f z^i = 0)) →
    ∀ a : ℂ, IsAlgebraic ℚ a → a ≠ 0 → ‖a‖ < 1 →
      (∀ j : ℕ, aeval (a^((2:ℕ)^j)) A ≠ 0) →
      Transcendental ℚ (f a)

theorem fullExtension_local_origin (q : ℕ) (hq : 2 ≤ q) :
    fullExtension q =ᶠ[𝓝 (0:ℂ)] wordSeries q := by
  exact fullExtension_agrees_locally (by omega : 1 ≤ q) (k := 0)
    (z := 0) (by simp [level_zero])

theorem fullExtension_functional {q : ℕ} (hq : 2 ≤ q) {z : ℂ}
    (hz : ‖z‖ < 1) (hr : z ≠ (q:ℂ)⁻¹) :
    fullExtension q (z^2) = ((q:ℂ)*z-1)*fullExtension q z + (q:ℂ)*z := by
  have hs : ‖z^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  obtain ⟨k,hk⟩ := some_level_of_norm_lt_one q (by omega) (z^2) hs
  have hK := (level_succ q k z).mpr hk
  rw [fullExtension_eq_level (by omega : 1 ≤ q) hk, fullExtension_eq_level (by omega : 1 ≤ q) hK]
  change extension q k (z^2) =
    ((q:ℂ)*z-1)*(((q:ℂ)*z-extension q k (z^2))/(1-(q:ℂ)*z))+(q:ℂ)*z
  have hden : 1-(q:ℂ)*z ≠ 0 := fun h => hr ((denominator_root_iff (by omega) z).mp h)
  have H := div_mul_cancel₀ ((q:ℂ)*z-extension q k (z^2)) hden
  linear_combination H

/-- Transcendence at every nonzero algebraic point away from the pole
orbit, with Nishioka's general theorem as the sole external input. -/
theorem every_regular_point_transcendental (hN : NishiokaAffine)
    (q : ℕ) (hq : 2 ≤ q) (a : ℂ) (ha : IsAlgebraic ℚ a)
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (hp : ¬ dyadicPole q a) :
    Transcendental ℚ (fullExtension q a) := by
  let c (n : ℕ) : ℚ := if n=0 then 0 else unborderedCount q n
  let A : ℚ[X] := C (q:ℚ)*X-1
  let B : ℚ[X] := C (q:ℚ)*X
  have hbase := fullExtension_local_origin q hq
  have hbase0 : AnalyticAt ℂ (fullExtension q) (0:ℂ) :=
    (wordSeries_analytic q (by omega) 0 (by simp)).congr hbase.symm
  have hrat : fullExtension q =ᶠ[𝓝 (0:ℂ)] fun z => ∑' n, (c n : ℂ)*z^n := by
    refine hbase.trans (Filter.EventuallyEq.of_eq ?_)
    funext z
    unfold wordSeries
    apply tsum_congr
    intro n
    by_cases h : n=0 <;> simp [coefficient,c,h]
  have hEq : ∀ᶠ z in 𝓝 (0:ℂ),
      fullExtension q (z^2) = aeval z A * fullExtension q z + aeval z B := by
    have H : ContinuousAt (fun z : ℂ => ‖z‖) (0:ℂ) := by fun_prop
    have Hh : ‖(0:ℂ)‖ < 1 := by simp
    have hne : (0:ℂ) ≠ (q:ℂ)⁻¹ := (inv_ne_zero (by exact_mod_cast (show q ≠ 0 by omega))).symm
    filter_upwards [H.eventually_lt continuousAt_const Hh,eventually_ne_nhds hne] with z hz hZ
    simpa [A,B] using fullExtension_functional hq hz hZ
  refine hN (fullExtension q) c A B hbase0 hrat (fullExtension_meromorphic q hq) hEq ?_ a ha ha0 ha1 ?_
  · intro d p hd HR
    apply wordSeries_no_polynomial_relation q hq d p hd
    filter_upwards [HR,hbase] with z hZ hE
    simpa only [hE] using hZ
  · intro j h
    apply hp
    refine ⟨j,?_⟩
    have hh : (q:ℂ)*a^((2:ℕ)^j)-1 = 0 := by simpa [A] using h
    apply (denominator_root_iff (by omega) _).mp
    linear_combination -hh

theorem special_point_regular (q : ℕ) (hq : 2 ≤ q) :
    ¬ dyadicPole q (((q:ℂ)⁻¹)^2) := by
  have hr : (0:ℝ) < (q:ℝ)⁻¹ := by positivity
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hr1 := inv_lt_one_of_one_lt₀ hq'
  rintro ⟨j,hj⟩
  have H' : ((q:ℝ)⁻¹)^(2*((2:ℕ)^j)) = (q:ℝ)⁻¹ := by
    rw [← Complex.ofReal_inj]
    simpa only [Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,pow_mul] using hj
  have H2 : 1 < 2*((2:ℕ)^j) := by
    have hp : 0 < (2:ℕ)^j := by positivity
    omega
  have H3 := (pow_right_strictAnti₀ hr hr1) H2
  change ((q:ℝ)⁻¹)^(2*((2:ℕ)^j)) < ((q:ℝ)⁻¹)^1 at H3
  rw [H',pow_one] at H3
  exact lt_irrefl _ H3

/-- The probability in the question, not just an abstract system value,
is transcendental relative to Nishioka's general theorem. -/
theorem unbordered_limiting_probability_transcendental (hN : NishiokaAffine)
    (q : ℕ) (hq : 2 ≤ q) : Transcendental ℚ ((1 - ∑' i, borderMass q i : ℝ):ℂ) := by
  let a := ((q:ℂ)⁻¹)^2
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hA : IsAlgebraic ℚ a := by
    apply (isAlgebraic_iff_isIntegral).mpr
    exact ((isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff).mpr
      (isAlgebraic_natCast (R := ℚ) (A := ℂ) q))).pow 2)
  have ha0 : a ≠ 0 := pow_ne_zero _ (inv_ne_zero hqC)
  have ha1 : ‖a‖ < 1 := by
    change ‖((q:ℂ)⁻¹)^2‖ < 1
    rw [norm_pow,norm_inv,Complex.norm_natCast]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq') (by decide)
  have H := every_regular_point_transcendental hN q hq a hA ha0 ha1 (special_point_regular q hq)
  rw [fullExtension_eq_level (by omega : 1 ≤ q) (special_point_initial q hq)] at H
  change Transcendental ℚ (wordSeries q a) at H
  rw [value_at_special_point q hq] at H
  intro hh
  have HI := (isAlgebraic_iff_isIntegral (K := ℚ)).mp hh
  have HH := (isIntegral_one (R := ℚ) (B := ℂ)).sub HI
  apply H
  apply isAlgebraic_iff_isIntegral.mpr
  push_cast at HH
  rw [Complex.ofReal_tsum]
  simpa using HH

#print axioms every_regular_point_transcendental
#print axioms unbordered_limiting_probability_transcendental
end KiwiLean.Wave44_5

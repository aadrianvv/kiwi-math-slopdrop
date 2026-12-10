module

public import KiwiLean.Wave44_5Support.Wave44_5ExactPoleSet
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

open scoped BigOperators Topology Polynomial
open Filter Set Polynomial
namespace KiwiLean.Wave44_5

noncomputable def radialPole (q j : ℕ) : ℝ := ((q:ℝ)⁻¹) ^ ((2:ℝ)^j)⁻¹

theorem radialPole_between (q : ℕ) (hq : 2 ≤ q) (j : ℕ) :
    0 < radialPole q j ∧ radialPole q j < 1 := by
  have H : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  exact ⟨Real.rpow_pos_of_pos (by positivity) _,
    Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ H) (by positivity)⟩

theorem radialPole_power (q : ℕ) (hq : 2 ≤ q) (j : ℕ) :
    (radialPole q j)^((2:ℕ)^j) = (q:ℝ)⁻¹ := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [radialPole,← Real.rpow_mul_natCast (by positivity)]
  have H : (((2:ℝ)^j)⁻¹ * (((2:ℕ)^j : ℕ) : ℝ)) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  rw [H,Real.rpow_one]

theorem radialPole_injective (q : ℕ) (hq : 2 ≤ q) : Function.Injective (radialPole q) := by
  intro i j h
  have Hi := radialPole_power q hq i
  have Hj := radialPole_power q hq j
  rw [← h] at Hj
  have He := (pow_right_strictAnti₀ (radialPole_between q hq i).1
      (radialPole_between q hq i).2).injective (Hi.trans Hj.symm)
  exact (Nat.pow_right_inj (show (1:ℕ)<2 by decide)).mp He

theorem leading_coefficient_at_simple_pole {f : ℂ → ℂ} {a : ℂ}
    (hP : SimplePole f a) (d : ℕ) (p : ℕ → ℂ[X])
    (h0 : ∀ᶠ z in 𝓝[≠] a, ∑ i ∈ Finset.range (d+1), (p i).eval z * f z^i = 0) :
    (p d).eval a = 0 := by
  obtain ⟨g,hg,hg0,hgEq⟩ := hP
  let G (z : ℂ) := ∑ i ∈ Finset.range (d+1), (p i).eval z * g z^i * (z-a)^(d-i)
  have hcS (s : Finset ℕ) :
      ContinuousAt (fun z => ∑ i ∈ s, (p i).eval z * g z^i * (z-a)^(d-i)) a := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const (x := a) (y := (0:ℂ)))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((((p i).continuous.continuousAt).mul (hg.continuousAt.pow i)).mul (by fun_prop)).add ih
  have hc : ContinuousAt G a := hcS _
  have hzero : ∀ᶠ z in 𝓝[≠] a, G z = 0 := by
    filter_upwards [h0,hgEq] with z hZ hE
    have H : G z = (∑ i ∈ Finset.range (d+1), (p i).eval z * f z^i) * (z-a)^d := by
      unfold G
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_range.mp hi
      change (z-a)*f z = g z at hE
      have HH : (z-a)^d = (z-a)^i*(z-a)^(d-i) := by
        rw [← pow_add,show i+(d-i)=d by omega]
      rw [← hE,mul_pow,HH]
      ring
    simp [H,hZ]
  have H0 : G a = 0 := tendsto_nhds_unique
    (hc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (show G =ᶠ[𝓝[≠] a] (fun _ => 0) from hzero).symm)
  have HD : G a = (p d).eval a*g a^d := by
    unfold G
    rw [Finset.sum_range_succ]
    have HH : (∑ i ∈ Finset.range d, (p i).eval a * g a^i * (a-a)^(d-i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have H := Finset.mem_range.mp hi
      simp [zero_pow (show d-i ≠ 0 by omega)]
    rw [HH]
    simp
  rw [HD] at H0
  exact (mul_eq_zero.mp H0).resolve_right (pow_ne_zero d hg0)

/-- No nontrivial polynomial identity in the germ of the actual word
series at the origin. Coefficients are even allowed in C[z]. -/
theorem wordSeries_no_polynomial_relation (q : ℕ) (hq : 2 ≤ q)
    (d : ℕ) (p : ℕ → ℂ[X]) (hd : p d ≠ 0) :
    ¬ (∀ᶠ z in 𝓝 (0:ℂ), ∑ i ∈ Finset.range (d+1), (p i).eval z * wordSeries q z^i = 0) := by
  intro h
  let U : Set ℂ := {z | ‖z‖ < 1}
  let F (z : ℂ) := ∑ i ∈ Finset.range (d+1), (p i).eval z * fullExtension q z^i
  have hM : MeromorphicOn F U := by
    intro z hz
    have Hsum : F = ∑ i ∈ Finset.range (d+1), (fun w : ℂ => (p i).eval w * fullExtension q w^i) := by
      funext w
      simp only [Finset.sum_apply]
      rfl
    rw [Hsum]
    have hF := fullExtension_meromorphic q hq z hz
    apply MeromorphicAt.sum
    intro i _
    have hP : AnalyticAt ℂ (fun z : ℂ => (p i).eval z) z := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (p i) z (mem_univ _)
    exact hP.meromorphicAt.mul (hF.pow i)
  have hU : IsPreconnected U := by
    have HE : U = Metric.ball (0:ℂ) 1 := by ext z; simp [U,Metric.mem_ball,dist_zero_right]
    rw [HE]
    exact Metric.isPreconnected_ball
  have hF0 : ∀ᶠ z in 𝓝 (0:ℂ), F z = 0 := by
    have hE := fullExtension_agrees_locally (by omega : 1 ≤ q)
      (k := 0) (z := 0) (by simp [level_zero])
    filter_upwards [h,hE] with z hz hZ
    simpa [F,hZ,extension] using hz
  have hOrder : meromorphicOrderAt F 0 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hF0.filter_mono nhdsWithin_le_nhds)
  have hRoot (j : ℕ) : IsRoot (p d) (radialPole q j : ℂ) := by
    have ha : ‖(radialPole q j : ℂ)‖ < 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (radialPole_between q hq j).1.le]
      exact (radialPole_between q hq j).2
    have hp : dyadicPole q (radialPole q j : ℂ) := by
      refine ⟨j,?_⟩
      rw [← Complex.ofReal_pow,radialPole_power q hq j]
      push_cast
      rfl
    have hS := (fullExtension_exact_poles q hq _ ha).1.mpr hp
    have he := hM.meromorphicOrderAt_eq_top_of_isPreconnected hU
      (by simp [U] : (0:ℂ) ∈ U) (by exact ha) hOrder
    exact leading_coefficient_at_simple_pole hS d p (meromorphicOrderAt_eq_top_iff.mp he)
  apply hd
  apply eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (Complex.ofReal_injective.comp (radialPole_injective q hq)))
  rintro a ⟨j,rfl⟩
  exact hRoot j

#print axioms wordSeries_no_polynomial_relation
end KiwiLean.Wave44_5

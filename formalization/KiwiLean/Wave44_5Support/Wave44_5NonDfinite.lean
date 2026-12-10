module

public import KiwiLean.Wave44_5Support.Wave44_5NoAlgebraicRelation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open scoped BigOperators Topology Polynomial
open Filter Set Polynomial
namespace KiwiLean.Wave44_5

def PoleOrder (f : ℂ → ℂ) (a : ℂ) (m : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
    (fun z => (z-a)^m * f z) =ᶠ[𝓝[≠] a] g

theorem PoleOrder.deriv {f : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hm : 0 < m) (h : PoleOrder f a m) (hf : MeromorphicAt f a) :
    PoleOrder (deriv f) a (m+1) := by
  obtain ⟨g,hg,hg0,hgEq⟩ := h
  let G (z : ℂ) := (z-a)*_root_.deriv g z - (m:ℂ)*g z
  have H : AnalyticAt ℂ (fun z : ℂ => z-a) a := by fun_prop
  have HG : AnalyticAt ℂ G a := (H.mul hg.deriv).sub ((show AnalyticAt ℂ (fun _ : ℂ => (m:ℂ)) a from analyticAt_const).mul hg)
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨G,HG,?_ ,?_⟩
  · simp [G,hmC,hg0]
  · filter_upwards [hgEq,hgEq.nhdsNE_deriv,hf.eventually_analyticAt] with z hE hD hz
    change (z-a)^m * f z = g z at hE
    have Hpow := ((hasDerivAt_id z).sub_const a).pow m
    have Hf := hz.differentiableAt.hasDerivAt
    have HH := (Hpow.mul Hf).deriv
    change _root_.deriv (fun z => (z-a)^m*f z) z = _ at HH
    change _root_.deriv (fun z => (z-a)^m*f z) z = _root_.deriv g z at hD
    rw [HH] at hD
    simp only [id_eq,mul_one,Pi.pow_apply] at hD
    have HP : (z-a)*(z-a)^(m-1) = (z-a)^m := by
      rw [← pow_succ',Nat.sub_add_cancel hm]
    change (z-a)^(m+1)*_root_.deriv f z = G z
    dsimp [G]
    rw [← hD,← hE,pow_succ']
    calc
      _ = (z-a)*((m:ℂ)*(z-a)^(m-1)*f z + (z-a)^m*_root_.deriv f z) -
          (m:ℂ)*((z-a)*(z-a)^(m-1))*f z := by ring
      _ = _ := by rw [HP]; ring

theorem iterated_derivative_pole {f : ℂ → ℂ} {a : ℂ} (h : SimplePole f a)
    (n : ℕ) : PoleOrder (iteratedDeriv n f) a (n+1) := by
  have hm : MeromorphicAt f a := h.meromorphicAt
  have H (k : ℕ) : MeromorphicAt (iteratedDeriv k f) a := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hm
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simpa [PoleOrder,SimplePole] using h
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv (Nat.zero_lt_succ k) (H k)

/-- The leading polynomial of a differential relation must vanish at
every simple pole. The derivative of order i has pole order i+1. -/
theorem leading_differential_coefficient_zero {f : ℂ → ℂ} {a : ℂ}
    (h : SimplePole f a) (d : ℕ) (p : ℕ → ℂ[X])
    (h0 : ∀ᶠ z in 𝓝[≠] a, ∑ i ∈ Finset.range (d+1), (p i).eval z * iteratedDeriv i f z = 0) :
    (p d).eval a = 0 := by
  classical
  choose g hG hG0 hE using (iterated_derivative_pole h)
  let Q (z : ℂ) := ∑ i ∈ Finset.range (d+1), (p i).eval z * g i z * (z-a)^(d-i)
  have hcS (s : Finset ℕ) :
      ContinuousAt (fun z => ∑ i ∈ s, (p i).eval z * g i z * (z-a)^(d-i)) a := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const (x := a) (y := (0:ℂ)))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((((p i).continuous.continuousAt).mul (hG i).continuousAt).mul (by fun_prop)).add ih
  have hc : ContinuousAt Q a := hcS _
  have HE : ∀ᶠ z in 𝓝[≠] a, ∀ i ∈ Finset.range (d+1),
      (z-a)^(i+1) * iteratedDeriv i f z = g i z := by
    rw [Finset.eventually_all]
    exact fun i _ => hE i
  have hzero : Q =ᶠ[𝓝[≠] a] (fun _ => 0) := by
    filter_upwards [h0,HE] with z hZ hEg
    have HH : Q z = (∑ i ∈ Finset.range (d+1), (p i).eval z * iteratedDeriv i f z) * (z-a)^(d+1) := by
      unfold Q
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_range.mp hi
      have HP : (z-a)^(d+1) = (z-a)^(i+1)*(z-a)^(d-i) := by
        rw [← pow_add,show i+1+(d-i)=d+1 by omega]
      rw [← hEg i hi,HP]
      ring
    simp [HH,hZ]
  have H0 : Q a = 0 := tendsto_nhds_unique
    (hc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hzero.symm)
  have HD : Q a = (p d).eval a * g d a := by
    unfold Q
    rw [Finset.sum_range_succ]
    have HH : (∑ i ∈ Finset.range d, (p i).eval a * g i a * (a-a)^(d-i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have H := Finset.mem_range.mp hi
      simp [zero_pow (show d-i ≠ 0 by omega)]
    rw [HH]
    simp
  rw [HD] at H0
  exact (mul_eq_zero.mp H0).resolve_right (hG0 d)


/-- The actual series satisfies no nontrivial polynomial-coefficient
linear differential equation, even with complex coefficients. -/
theorem wordSeries_not_dfinite (q : ℕ) (hq : 2 ≤ q)
    (d : ℕ) (p : ℕ → ℂ[X]) (hd : p d ≠ 0) :
    ¬ (∀ᶠ z in 𝓝 (0:ℂ), ∑ i ∈ Finset.range (d+1), (p i).eval z * iteratedDeriv i (wordSeries q) z = 0) := by
  intro h
  let U : Set ℂ := {z | ‖z‖ < 1}
  let F (z : ℂ) := ∑ i ∈ Finset.range (d+1), (p i).eval z * iteratedDeriv i (fullExtension q) z
  have hM : MeromorphicOn F U := by
    intro z hz
    have Hsum : F = ∑ i ∈ Finset.range (d+1),
        (fun w : ℂ => (p i).eval w * iteratedDeriv i (fullExtension q) w) := by
      funext w
      simp only [Finset.sum_apply]
      rfl
    rw [Hsum]
    have hF (i : ℕ) : MeromorphicAt (iteratedDeriv i (fullExtension q)) z := by
      induction i with
      | zero => simpa only [iteratedDeriv_zero,extension] using fullExtension_meromorphic q hq z hz
      | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
    apply MeromorphicAt.sum
    intro i _
    have hP : AnalyticAt ℂ (fun z : ℂ => (p i).eval z) z :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (p i) z (mem_univ _)
    exact hP.meromorphicAt.mul (hF i)
  have hU : IsPreconnected U := by
    have HE : U = Metric.ball (0:ℂ) 1 := by ext z; simp [U,Metric.mem_ball,dist_zero_right]
    rw [HE]
    exact Metric.isPreconnected_ball
  have hF0 : ∀ᶠ z in 𝓝 (0:ℂ), F z = 0 := by
    have hE (i : ℕ) : iteratedDeriv i (fullExtension q) =ᶠ[𝓝 (0:ℂ)] iteratedDeriv i (wordSeries q) := by
      induction i with
      | zero =>
        simpa only [iteratedDeriv_zero,extension] using fullExtension_agrees_locally (by omega : 1 ≤ q)
          (k := 0) (z := 0) (by simp [level_zero])
      | succ i ih => simp only [iteratedDeriv_succ]; exact ih.deriv
    have H : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ Finset.range (d+1),
        iteratedDeriv i (fullExtension q) z = iteratedDeriv i (wordSeries q) z := by
      rw [Finset.eventually_all]
      exact fun i _ => hE i
    filter_upwards [h,H] with z hz hZ
    unfold F
    rw [← hz]
    exact Finset.sum_congr rfl (fun i hi => by rw [hZ i hi])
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
    exact leading_differential_coefficient_zero hS d p (meromorphicOrderAt_eq_top_iff.mp he)
  apply hd
  apply eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (Complex.ofReal_injective.comp (radialPole_injective q hq)))
  rintro a ⟨j,rfl⟩
  exact hRoot j

#print axioms wordSeries_not_dfinite
end KiwiLean.Wave44_5

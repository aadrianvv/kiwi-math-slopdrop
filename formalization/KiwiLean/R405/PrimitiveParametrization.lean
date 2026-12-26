import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # R405: primitive holomorphic curve parametrizations

These are literal complex power series at zero, not formal assumptions of injectivity.
The first coordinate is the monomial z^k. A possible collision between two nonzero
parameters differs by a k-th root of unity. A finite shrinking makes all nontrivial
rotations with unequal second germs disjoint off zero. Taylor uniqueness shows that
the manuscript's gcd hypothesis on the actual Taylor support is exactly sufficient. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- A rotational symmetry of an analytic germ forces the corresponding symmetry of
each Taylor coefficient, including at a branched/singular parametrization. -/
theorem rotation_fixes_support {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {ζ : ℂ}
    (hfix : (fun z => f (ζ*z)) =ᶠ[𝓝 0] f) {n : ℕ} (hn : p.coeff n ≠ 0) :
    ζ^n = 1 := by
  let L : ℂ →L[ℂ] ℂ := ζ • ContinuousLinearMap.id ℂ ℂ
  have hp0 : HasFPowerSeriesAt f p (L 0) := by simpa [L] using hp
  have hg : HasFPowerSeriesAt (f ∘ L) (p.compContinuousLinearMap L) 0 :=
    hp0.compContinuousLinearMap
  have H := hg.eq_formalMultilinearSeries_of_eventually hp (by simpa [Filter.EventuallyEq, Function.comp_def,L] using hfix)
  have hc := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) H
  have hleft : (p.compContinuousLinearMap L).coeff n = ζ^n * p.coeff n := by
    change p n (fun _ => L 1) = _
    simp [L]
  change (p.compContinuousLinearMap L).coeff n = p.coeff n at hc
  rw [hleft] at hc
  exact (mul_right_cancel₀ hn (hc.trans (one_mul _).symm))

/-- Absence of rotational germ stabilizers makes this actual analytic curve chart
injective on one open disk, simultaneously at the origin and all nearby points. -/
theorem primitive_germ_injective {k : ℕ} (hk : 0 < k) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hprim : ∀ ζ : ℂ, ζ^k = 1 → ζ ≠ 1 → ¬ ((fun z => f (ζ*z)) =ᶠ[𝓝 0] f)) :
    ∃ r : ℝ, 0 < r ∧ InjOn (fun z : ℂ => (z^k,f z)) (Metric.ball 0 r) := by
  classical
  let A := Polynomial.nthRootsFinset k (1 : ℂ)
  have H : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ ζ ∈ A, ζ ≠ 1 → f (ζ*z) ≠ f z := by
    apply A.eventually_all.mpr
    intro ζ hζ
    by_cases h : ζ = 1
    · exact .of_forall fun _ h' => (h' h).elim
    have Hζ : ζ^k=1 := (Polynomial.mem_nthRootsFinset hk 1).mp hζ
    have hf' : AnalyticAt ℂ f (ζ*0) := by simpa using hf
    have hcomp : AnalyticAt ℂ (fun z : ℂ => f (ζ*z)) 0 := hf'.comp (by fun_prop)
    exact ((hcomp.eventually_eq_or_eventually_ne hf).resolve_left (hprim ζ Hζ h)).mono
      (fun z hz _ => hz)
  have H' := eventually_nhdsWithin_iff.mp H
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp H'
  refine ⟨r,hr,?_⟩
  intro x hx y _ hxy
  have hxy₁ : x^k = y^k := congrArg Prod.fst hxy
  have hxy₂ : f x = f y := congrArg Prod.snd hxy
  by_cases hx' : x=0
  · subst x
    have he : y^k=0 := hxy₁.symm.trans (zero_pow hk.ne')
    by_contra hy
    exact (pow_ne_zero _ (Ne.symm hy)) he
  let ζ := y/x
  have hζ : ζ^k=1 := by rw [show ζ^k = y^k / x^k by rw [← div_pow], ← hxy₁, div_self (pow_ne_zero _ hx')]
  have hzx : ζ*x=y := div_mul_cancel₀ _ hx'
  by_contra hne
  have hn : ζ ≠ 1 := fun hh => hne (by simpa [hh] using hzx)
  have bad := hB hx hx' ζ ((Polynomial.mem_nthRootsFinset hk 1).mpr hζ) hn
  exact bad (hzx ▸ hxy₂.symm)

/-- Primitive support condition on the true second Taylor series, even if its first
nonzero derivative has order greater than one. -/
theorem primitive_taylor_parametrization {k : ℕ} (hk : 0 < k)
    {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hprim : ∀ m : ℕ, m ∣ k → (∀ n : ℕ, p.coeff n ≠ 0 → m ∣ n) → m = 1) :
    ∃ r : ℝ, 0 < r ∧ InjOn (fun z : ℂ => (z^k, f z)) (Metric.ball 0 r) := by
  apply primitive_germ_injective hk hp.analyticAt
  intro ζ hroot hne hfix
  apply hne
  apply orderOf_eq_one_iff.mp
  apply hprim _ (orderOf_dvd_iff_pow_eq_one.mpr hroot)
  exact fun n hn => orderOf_dvd_iff_pow_eq_one.mpr (rotation_fixes_support hp hfix hn)

#print axioms primitive_taylor_parametrization
end KiwiLean.R405

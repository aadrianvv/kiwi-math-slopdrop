import KiwiLean.R405.PrimitiveParametrization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # R405: distinguishing pointed curve germs by common root substitutions

The common cover is an actual finite branched power map on complex disks. If its
finitely many lifted comparisons all disagree as germs, the images in the bidisk
meet only at the center after shrinking. This supplies the difficult equal-image-point
Hausdorff separation used in the forward-germ surface. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- A nonconstant complex power maps the filter of neighborhoods of zero onto itself,
without imposing any single-valued choice of root. -/
theorem power_nhds_zero {a : ℕ} (ha : 0 < a) :
    Filter.map (fun z : ℂ => z^a) (𝓝 0) = 𝓝 0 := by
  ext V
  change (fun z : ℂ => z^a) ⁻¹' V ∈ 𝓝 0 ↔ V ∈ 𝓝 0
  constructor
  · intro hn
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hn
    refine Metric.mem_nhds_iff.mpr ⟨r^a, pow_pos hr _, ?_⟩
    intro w hw
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w ha
    apply hB
    rw [Metric.mem_ball, dist_zero_right]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le ha.ne').mp
      (by simpa only [Metric.mem_ball, dist_zero_right, norm_pow] using hw)
  · intro hn
    have H : Tendsto (fun z : ℂ => z^a) (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa [zero_pow ha.ne'] using ((by fun_prop : Continuous (fun z : ℂ => z^a)).tendsto 0)
    exact H hn

theorem scaled_power_nhds_zero {v : ℂ} (hv : v ≠ 0) {k : ℕ} (hk : 0 < k) :
    Filter.map (fun z : ℂ => v*z^k) (𝓝 0) = 𝓝 0 := by
  change Filter.map ((v*·) ∘ (fun z : ℂ => z^k)) _ = _
  rw [← Filter.map_map, power_nhds_zero hk, map_mul_left_nhds₀ hv, mul_zero]

/-- Every possible off-center intersection of two monomial charts comes from
one of finitely many rotations on the common power cover. -/
theorem distinct_chart_germs_separate {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hne : ∀ ζ : ℂ, ζ^b=1 →
      ¬ ((fun z : ℂ => f (z^b)) =ᶠ[𝓝 0] (fun z => g (ζ*z^a)))) :
    ∃ r : ℝ, 0<r ∧ ∀ s t : ℂ, ‖s‖<r → s^a=t^b → f s=g t → s=0 ∧ t=0 := by
  classical
  let A := Polynomial.nthRootsFinset b (1:ℂ)
  have H : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ ζ ∈ A, f (z^b) ≠ g (ζ*z^a) := by
    apply A.eventually_all.mpr
    intro ζ hζ
    have hf' : AnalyticAt ℂ f ((0:ℂ)^b) := by simpa [zero_pow hb.ne'] using hf
    have hg' : AnalyticAt ℂ g (ζ*(0:ℂ)^a) := by simpa [zero_pow ha.ne'] using hg
    have hfu : AnalyticAt ℂ (fun z : ℂ => f (z^b)) 0 := hf'.comp (f := fun z : ℂ => z^b) (by fun_prop)
    have hgu : AnalyticAt ℂ (fun z : ℂ => g (ζ*z^a)) 0 := hg'.comp (f := fun z : ℂ => ζ*z^a) (by fun_prop)
    exact (hfu.eventually_eq_or_eventually_ne hgu).resolve_left
      (hne ζ ((Polynomial.mem_nthRootsFinset hb 1).mp hζ))
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp H)
  refine ⟨r^b,pow_pos hr _,?_⟩
  intro s t hs hst he
  by_cases hs0 : s=0
  · refine ⟨hs0,?_⟩
    by_contra ht0
    exact (pow_ne_zero b ht0) (by simpa [hs0,zero_pow ha.ne'] using hst.symm)
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq s hb
  have hz0 : z ≠ 0 := fun h => hs0 (by rw [h,zero_pow hb.ne'])
  have hz : z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hb.ne').mp (by simpa using hs)
  let ζ := t/z^a
  have hza : z^a ≠ 0 := pow_ne_zero _ hz0
  have hc : (z^b)^a = (z^a)^b := by simp only [← pow_mul, Nat.mul_comm]
  have hζ : ζ^b=1 := by
    dsimp [ζ]
    rw [div_pow, ← hst, hc, div_self (pow_ne_zero _ hza)]
  have heq : ζ*z^a=t := div_mul_cancel₀ _ hza
  exact False.elim ((hB hz hz0 ζ ((Polynomial.mem_nthRootsFinset hb 1).mpr hζ))
    (by simpa only [heq] using he))

#print axioms distinct_chart_germs_separate
end KiwiLean.R405

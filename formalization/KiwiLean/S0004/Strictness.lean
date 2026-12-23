import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-! S0004 §4: upgrading nonconstant averaged polynomial to strictness via
concavity and evenness. The mixed-volume inequality providing the concavity
input itself is not asserted here. -/
namespace KiwiLean.S0004

open Polynomial Set
open scoped Polynomial

lemma even_concave_max {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc (-1) 1) g)
    (he : ∀ t, t ∈ Icc (-1 : ℝ) 1 → g (-t) = g t)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : g t ≤ g 0 := by
  have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hgc := hg.2
  have H := @hgc t ht (-t) hnt (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at H
  have hzero : (1/2 : ℝ)*t+(1/2)*(-t) = 0 := by ring
  rw [hzero,he t ht] at H
  linarith

lemma even_concave_min {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc (-1) 1) g)
    (he : ∀ t, t ∈ Icc (-1 : ℝ) 1 → g (-t) = g t)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : g 1 ≤ g t := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hgc := hg.2
  have H := @hgc (-1) hm1 1 h1 ((1-t)/2) ((1+t)/2)
    (by linarith [ht.2]) (by linarith [ht.1]) (by ring)
  simp only [smul_eq_mul] at H
  have ht' : ((1-t)/2)*(-1)+((1+t)/2)*1 = t := by ring
  rw [ht',he 1 h1] at H
  nlinarith

/-- Even concavity and a nonconstant polynomial power imply strict gain at the
midpoint. The degree condition is substantive: a mere nonzero δ is not enough
unless the averaged polynomial stays nonconstant. -/
theorem strict_midpoint_of_polynomial_power (p : ℝ[X]) (k : ℕ) {g : ℝ → ℝ}
    (hnc : 0 < p.natDegree)
    (hg : ConcaveOn ℝ (Icc (-1) 1) g)
    (he : ∀ t, t ∈ Icc (-1 : ℝ) 1 → g (-t) = g t)
    (hval : ∀ t ∈ Icc (-1 : ℝ) 1, p.eval t = (g t)^k) : g 1 < g 0 := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hle := even_concave_max hg he h1
  by_contra hn
  have heq : g 1 = g 0 := le_antisymm hle (le_of_not_gt hn)
  have hconst : ∀ t ∈ Icc (-1 : ℝ) 1, g t = g 0 := by
    intro t ht
    exact le_antisymm (even_concave_max hg he ht) (heq ▸ even_concave_min hg he ht)
  have hpeq : p = C ((g 0)^k) := by
    apply eq_of_infinite_eval_eq
    refine (Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono ?_
    intro t ht
    simp [hval t ht,hconst t ht]
  rw [hpeq,natDegree_C] at hnc
  exact Nat.lt_irrefl _ hnc

end KiwiLean.S0004

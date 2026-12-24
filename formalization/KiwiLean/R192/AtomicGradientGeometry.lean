module

public import KiwiLean.R192.AtomicPolarSupport
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # The atomic gradient is driven by a strictly increasing scalar response -/

namespace KiwiLean.R192.AtomicGradientGeometry

open AtomicGaugeDerivatives AtomicPolarSupport Set Filter Metric
open scoped BigOperators InnerProductSpace Topology
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

theorem response_nonneg_formula {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    response p t = p * t ^ (p - 1) := by
  rcases ht.eq_or_lt with e | e
  · subst t
    simp [response, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hp))]
  · rw [response, abs_of_pos e, mul_assoc, ← Real.rpow_add_one e.ne', show p - 2 + 1 = p - 1 by ring]

theorem response_neg_formula {p t : ℝ} (ht : t < 0) :
    response p t = -(p * (-t) ^ (p - 1)) := by
  rw [response, abs_of_neg ht, mul_assoc]
  have hr := Real.rpow_add_one (x := -t) (neg_ne_zero.mpr ht.ne) (p - 2)
  rw [show p - 2 + 1 = p - 1 by ring] at hr
  rw [hr]
  ring

theorem strictMono_response {p : ℝ} (hp : 1 < p) : StrictMono (response p) := by
  intro x y hxy
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : 0 < p - 1 := sub_pos.mpr hp
  by_cases hx : 0 ≤ x
  · rw [response_nonneg_formula hp hx, response_nonneg_formula hp (hx.trans hxy.le)]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hpow) hp0
  push Not at hx
  by_cases hy : 0 ≤ y
  · rw [response_neg_formula hx, response_nonneg_formula hp hy]
    exact (neg_neg_of_pos (mul_pos hp0 (Real.rpow_pos_of_pos (neg_pos.mpr hx) _))).trans_le
      (mul_nonneg hp0.le (Real.rpow_nonneg hy _))
  push Not at hy
  rw [response_neg_formula hx, response_neg_formula hy]
  exact neg_lt_neg (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) hpow) hp0)

theorem some_nonzero_projection (a : ι → E) (span : Submodule.span ℝ (Set.range a) = ⊤)
    {x : E} (hx : x ≠ 0) : ∃ i, ⟪a i, x⟫_ℝ ≠ 0 := by
  by_contra! h
  let L := (innerSL ℝ x).toLinearMap
  have hl : Submodule.span ℝ (Set.range a) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪x, a i⟫_ℝ = 0
    rw [real_inner_comm, h i]
  have hz := LinearMap.mem_ker.mp (hl (span ▸ Submodule.mem_top (x := x)))
  exact hx (inner_self_eq_zero.mp hz)

theorem potential_pos_of_span {p : ℝ} (a : ι → E) (span : Submodule.span ℝ (Set.range a) = ⊤)
    {x : E} (hx : x ≠ 0) : 0 < potential p a x := by
  obtain ⟨i, hi⟩ := some_nonzero_projection a span hx
  unfold potential
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hi) p).trans_le
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg ⟪a j, x⟫_ℝ) p)
      (Finset.mem_univ i))

theorem gradient_strict_monotone_pair {p : ℝ} (hp : 1 < p) (a : ι → E)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {x y : E} (hxy : x ≠ y) :
    0 < ⟪gradient p a x - gradient p a y, x - y⟫_ℝ := by
  have heq : ⟪gradient p a x - gradient p a y, x - y⟫_ℝ =
      ∑ i, (response p ⟪a i, x⟫_ℝ - response p ⟪a i, y⟫_ℝ) *
        (⟪a i, x⟫_ℝ - ⟪a i, y⟫_ℝ) := by
    simp only [gradient, ← Finset.sum_sub_distrib, sum_inner, inner_sub_left,
      real_inner_smul_left, inner_sub_right]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  obtain ⟨i, hi⟩ := some_nonzero_projection a span (sub_ne_zero.mpr hxy)
  rw [inner_sub_right] at hi
  have term {u v : ℝ} : u ≠ v → 0 < (response p u - response p v) * (u - v) := by
    intro huv
    rcases lt_or_gt_of_ne huv with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (strictMono_response hp h)) (sub_neg.mpr h)
    · exact mul_pos (sub_pos.mpr (strictMono_response hp h)) (sub_pos.mpr h)
  have all (j : ι) :
      0 ≤ (response p ⟪a j, x⟫_ℝ - response p ⟪a j, y⟫_ℝ) * (⟪a j, x⟫_ℝ - ⟪a j, y⟫_ℝ) := by
    by_cases h : ⟪a j, x⟫_ℝ = ⟪a j, y⟫_ℝ
    · simp [h]
    · exact (term h).le
  exact (term (sub_ne_zero.mp hi)).trans_le
    (Finset.single_le_sum (fun j _ => all j) (Finset.mem_univ i))

theorem gradient_injective {p : ℝ} (hp : 1 < p) (a : ι → E)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    Function.Injective (gradient p a) := by
  intro x y he
  by_contra h
  have hh := gradient_strict_monotone_pair hp a span h
  simp [he] at hh

end
end KiwiLean.R192.AtomicGradientGeometry

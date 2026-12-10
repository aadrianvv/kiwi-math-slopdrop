import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

open scoped InnerProductSpace

namespace KiwiLean.Wave1_1

theorem nonzero_pairing_of_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hspan : Submodule.span ℝ S = ⊤) {u : E} (hu : u ≠ 0) :
    ∃ x ∈ S, ⟪u, x⟫_ℝ ≠ 0 := by
  by_contra! h
  let f := (innerSL ℝ u).toLinearMap
  have hker : Submodule.span ℝ S ≤ f.ker :=
    Submodule.span_le.mpr (fun x hx => h x hx)
  rw [hspan] at hker
  have hself : ⟪u, u⟫_ℝ = 0 := hker (Submodule.mem_top (x := u))
  rw [real_inner_self_eq_norm_sq] at hself
  exact hu (norm_eq_zero.mp (by nlinarith [norm_nonneg u]))

def boundedDual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (R : ℝ) : Set E :=
  {u | ‖u‖ ≤ R ∧ ∀ x ∈ S, ∃ m : ℤ, ⟪u, x⟫_ℝ = m}

theorem boundedDual_finite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hspan : Submodule.span ℝ S = ⊤) (R : ℝ) :
    (boundedDual S R).Finite := by
  classical
  obtain ⟨T, hTS, _, hTspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  have hT : Submodule.span ℝ (T : Set E) = ⊤ := hTspan.trans hspan
  let N (x : T) : ℤ := ⌈R * ‖(x : E)‖⌉
  let code (u : boundedDual S R) (x : T) : ℤ := (u.property.2 x (hTS x.property)).choose
  have hcode (u : boundedDual S R) (x : T) :
      ⟪(u : E), (x : E)⟫_ℝ = (code u x : ℝ) :=
    (u.property.2 x (hTS x.property)).choose_spec
  have hcode_bounds (u : boundedDual S R) (x : T) : code u x ∈ Finset.Icc (-N x) (N x) := by
    have hn := Int.le_ceil (R * ‖(x : E)‖)
    have H := (abs_real_inner_le_norm (u : E) (x : E)).trans
      ((mul_le_mul_of_nonneg_right u.property.1 (norm_nonneg (x : E))).trans hn)
    rw [hcode] at H
    change |(code u x : ℝ)| ≤ (N x : ℝ) at H
    rw [Finset.mem_Icc]
    have h₁ : (-(N x : ℝ)) ≤ (code u x : ℝ) := (abs_le.mp H).1
    have h₂ : (code u x : ℝ) ≤ (N x : ℝ) := (abs_le.mp H).2
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  let encode (u : boundedDual S R) (x : T) : Finset.Icc (-N x) (N x) :=
    ⟨code u x, hcode_bounds u x⟩
  have hinj : Function.Injective encode := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    obtain ⟨x, hx, hnx⟩ := nonzero_pairing_of_span hT (sub_ne_zero.mpr hne)
    let i : T := ⟨x, hx⟩
    have H := congrArg (fun f => (f i : ℤ)) huv
    change code u i = code v i at H
    rw [inner_sub_left, hcode u i, hcode v i, H, sub_self] at hnx
    exact hnx rfl
  have := Finite.of_injective encode hinj
  exact Set.toFinite _


theorem dual_has_shortest
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hspan : Submodule.span ℝ S = ⊤)
    (hex : ∃ v : E, v ≠ 0 ∧ ∀ x ∈ S, ∃ m : ℤ, ⟪v, x⟫_ℝ = m) :
    ∃ u : E, u ≠ 0 ∧ (∀ x ∈ S, ∃ m : ℤ, ⟪u, x⟫_ℝ = m) ∧
      ∀ v : E, v ≠ 0 → (∀ x ∈ S, ∃ m : ℤ, ⟪v, x⟫_ℝ = m) → ‖u‖ ≤ ‖v‖ := by
  obtain ⟨v, hv, hvint⟩ := hex
  let T := boundedDual S ‖v‖ \ {0}
  have hT : T.Finite := (boundedDual_finite hspan ‖v‖).subset Set.sdiff_subset
  have hvT : v ∈ T := ⟨⟨le_rfl, hvint⟩, hv⟩
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image T norm hT ⟨v, hvT⟩
  have hu' : u ∈ boundedDual S ‖v‖ ∧ u ≠ 0 := hu
  refine ⟨u, hu'.2, hu'.1.2, fun w hw hwint => ?_⟩
  by_cases h : ‖w‖ ≤ ‖v‖
  · exact hmin w ⟨⟨h, hwint⟩, hw⟩
  · exact hu'.1.1.trans (le_of_not_ge h)

#print axioms boundedDual_finite
#print axioms dual_has_shortest
end KiwiLean.Wave1_1


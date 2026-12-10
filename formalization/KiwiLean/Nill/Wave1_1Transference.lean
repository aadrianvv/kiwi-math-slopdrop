import KiwiLean.Nill.Wave1_1PrimitiveDual
import KiwiLean.Nill.Wave1_1SliceSpan
import KiwiLean.Nill.Wave1_1DualSlice
import KiwiLean.Nill.Wave1_1FiniteDual
import KiwiLean.Nill.Wave1_1DualStructure
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped InnerProductSpace
namespace KiwiLean.Wave1_1

noncomputable def coverConstantSq : ℕ → ℝ
  | 0 => 0
  | n+1 => coverConstantSq n / (3/4) + 1/4

theorem coverConstantSq_nonneg (n : ℕ) : 0 ≤ coverConstantSq n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change 0 ≤ coverConstantSq n / (3/4) + 1/4
    positivity

universe u

/-- Squared covering radius bounded by a dimension constant divided by
a positive lower bound for squared norms of nonzero dual vectors. -/
theorem covering_by_dual_minimum (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
    ∀ (L : AddSubgroup E),
      Submodule.span ℝ (L : Set E) = ⊤ →
      Submodule.span ℝ (integerDual L : Set E) = ⊤ →
    ∀ (A : ℝ), 0 < A → (∀ v ∈ integerDual L, v ≠ 0 → A ≤ ‖v‖ ^ 2) →
    ∀ x : E, ∃ z ∈ L, ‖x - z‖ ^ 2 ≤ coverConstantSq n / A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ hn L hL hD A hA hbound x
    by_cases hzero : n = 0
    · have hs : Subsingleton E := Module.finrank_zero_iff.mp (hn.trans hzero)
      have hx : x = 0 := hs.allEq x 0
      refine ⟨0, L.zero_mem, ?_⟩
      simp [hx, hzero, coverConstantSq]
    let D := integerDual L
    have hDne : ∃ v ∈ D, v ≠ 0 := by
      obtain ⟨b, hb⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (by omega : 0 < Module.finrank ℝ E)
      obtain ⟨v, hv, hvb⟩ := nonzero_pairing_of_span hD hb
      exact ⟨v, hv, fun he => hvb (by simp [he])⟩
    have hex : ∃ v : E, v ≠ 0 ∧ ∀ y ∈ (L : Set E), ∃ k : ℤ, ⟪v, y⟫_ℝ = k := by
      obtain ⟨v, hv, hv0⟩ := hDne
      exact ⟨v, hv0, hv⟩
    obtain ⟨u, hu, huD, hshort⟩ := dual_has_shortest hL hex
    have hshort' (v : E) (hv : v ∈ D) (hv0 : v ≠ 0) := hshort v hv0 hv
    obtain ⟨a, ha, hua⟩ := shortest_dual_has_height_one L hu huD
      (nonzero_pairing_of_span hL hu) hshort
    let f := realHeight u
    let K := zeroSlice L u
    have hf : f ≠ 0 := by
      intro hf
      have hh : f a = 1 := hua
      simp [hf] at hh
    have hdim : Module.finrank ℝ f.ker + 1 = n :=
      Module.Dual.finrank_ker_add_one_of_ne_zero hf |>.trans hn
    have hKspan : Submodule.span ℝ (K : Set f.ker) = ⊤ :=
      primitive_slice_span L f ha hua huD hL
    have hKD : Submodule.span ℝ (integerDual K : Set f.ker) = ⊤ :=
      dual_slice_spans L hu hD
    have hA' : 0 < (3/4 : ℝ) * ‖u‖ ^ 2 := by
      have := norm_pos_iff.mpr hu
      positivity
    have hbK (v : f.ker) (hv : v ∈ integerDual K) (hvne : v ≠ 0) :
        (3/4 : ℝ) * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hvne' : (v : E) ≠ 0 := fun h => hvne (Subtype.ext h)
      have horth : ⟪(v : E), u⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact v.property
      have hvlift : (v : E) - ⟪(v : E), a⟫_ℝ • u ∈ D := by
        apply dual_lift_from_primitive_slice L ha hua huD
        intro y hy hy0
        exact hv ⟨y, hy0⟩ hy
      rw [sub_eq_add_neg, ← neg_smul] at hvlift
      exact shortest_dual_projected_sq D _ huD hvne' horth hvlift hshort'
    let B := coverConstantSq (Module.finrank ℝ f.ker) / ((3/4 : ℝ) * ‖u‖ ^ 2)
    have coverSlice (y : E) (hy : ⟪u, y⟫_ℝ = 0) :
        ∃ z, z ∈ L ∧ ⟪u, z⟫_ℝ = 0 ∧ ‖y - z‖ ^ 2 ≤ B := by
      obtain ⟨z, hz, hdist⟩ := ih (Module.finrank ℝ f.ker) (by omega)
        f.ker rfl K hKspan hKD _ hA' hbK ⟨y, hy⟩
      exact ⟨z, hz, z.property, hdist⟩
    obtain ⟨z, hz, hdist⟩ := cover_from_primitive_slice L ha hua B coverSlice x
    refine ⟨z, hz, hdist.trans ?_⟩
    have hU : 0 < ‖u‖ ^ 2 := by
      have := norm_pos_iff.mpr hu
      positivity
    have hb : A ≤ ‖u‖ ^ 2 := hbound u huD hu
    calc
      B + (1 / 4 : ℝ) / ‖u‖ ^ 2 = coverConstantSq n / ‖u‖ ^ 2 := by
        rw [← hdim, coverConstantSq]
        dsimp [B]
        field_simp [hU.ne']
      _ ≤ coverConstantSq n / A :=
        div_le_div_of_nonneg_left (coverConstantSq_nonneg n) hA hb

#print axioms covering_by_dual_minimum
end KiwiLean.Wave1_1


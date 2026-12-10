import KiwiLean.Nill.Wave1_1ConeCells
import KiwiLean.Nill.Wave1_1WeakCompositions
import Mathlib.Algebra.BigOperators.Finprod

open scoped BigOperators
namespace KiwiLean.Wave1_1

/-- The exact count of lattice points in a height-n slice of a simplicial
height-one cone, as a sum of stars-and-bars terms indexed by the cell. -/
theorem cone_slice_count
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Nonempty I]
    (b : Module.Basis I ℝ E) (L : Submodule ℤ E) (hb : ∀ i, b i ∈ L)
    (H : E →ₗ[ℝ] ℝ) (hH : ∀ i, H (b i) = 1) (hint : ∀ r : L, ∃ k : ℤ, H (r:E) = k)
    [Finite {r : L // (r : E) ∈ ZSpan.fundamentalDomain b}] (n : ℕ) :
    Nat.card {x : {x : L // ∀ i, 0 ≤ b.repr (x:E) i} // H (x.val:E) = n} =
    ∑ᶠ r : {r : {r : L // (r:E) ∈ ZSpan.fundamentalDomain b} //
        (⌊H (r.val:E)⌋ : ℤ).toNat ≤ n},
      Nat.multichoose (Fintype.card I) (n-(⌊H (r.val.val:E)⌋ : ℤ).toNat) := by
  classical
  let R := {r : L // (r:E) ∈ ZSpan.fundamentalDomain b}
  let ht (r : R) : ℕ := (⌊H (r.val:E)⌋ : ℤ).toNat
  let Rn := {r : R // ht r ≤ n}
  let := Fintype.ofFinite Rn
  have hh (r : R) : H (r.val:E) = (ht r : ℝ) := by
    obtain ⟨k, hk⟩ := hint r.val
    have hnon := (cell_height_bound b H hH r.property).1
    rw [hk] at hnon ⊢
    have hk0 : 0 ≤ k := by exact_mod_cast hnon
    change (k : ℝ) = (((⌊H (r.val:E)⌋ : ℤ).toNat : ℕ) : ℝ)
    rw [hk, Int.floor_intCast]
    exact_mod_cast (Int.toNat_of_nonneg hk0).symm
  let e := coneLatticeEquiv b L hb
  have hHeight (r : R) (a : I → ℕ) :
      H (((e.symm (r,a)).val : L) : E) = (ht r : ℝ) + ∑ i, (a i : ℝ) := by
    change H ((r.val:E) + coneCellShift b a) = _
    rw [cone_rebuilt_height b H hH, hh]
  let e₁ := e.symm.subtypeEquiv (q := fun x => H (x.val:E) = n)
    (p := fun ra : R × (I → ℕ) => ht ra.1 + ∑ i, ra.2 i = n) (by
      rintro ⟨r,a⟩
      have he : H (((e.symm (r,a)).val : L) : E) = ((ht r + ∑ i, a i : ℕ) : ℝ) := by
        rw [hHeight, Nat.cast_add, Nat.cast_sum]
      rw [he]
      exact ⟨by intro h; exact_mod_cast h, by intro h; exact_mod_cast h⟩)
  let e₂ : {ra : R × (I → ℕ) // ht ra.1 + ∑ i, ra.2 i = n} ≃
      Σ r : Rn, {a : I → ℕ // ∑ i, a i = n-ht r.val} :=
    { toFun := fun ra => ⟨⟨ra.val.1, by have := ra.property; omega⟩,
        ⟨ra.val.2, by
          change (∑ i, ra.val.2 i) = n - ht ra.val.1
          have := ra.property
          omega⟩⟩
      invFun := fun ra => ⟨(ra.1.val, ra.2.val), by
        change ht ra.1.val + (∑ i, ra.2.val i) = n
        have h₁ := ra.1.property
        have h₂ := ra.2.property
        omega⟩
      left_inv := by rintro ⟨⟨r,a⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨r,hr⟩,⟨a,ha⟩⟩; rfl }
  have hf (r : Rn) : Finite {a : I → ℕ // ∑ i, a i = n-ht r.val} :=
    Finite.of_injective (weak_composition_equiv I _).toFun (weak_composition_equiv I _).injective
  rw [Nat.card_congr (e₁.symm.trans e₂), Nat.card_sigma]
  simp_rw [weak_composition_count]
  change _ = ∑ᶠ r : Rn, Nat.multichoose (Fintype.card I) (n - ht r.val)
  rw [finsum_eq_sum_of_fintype]

#print axioms cone_slice_count
end KiwiLean.Wave1_1


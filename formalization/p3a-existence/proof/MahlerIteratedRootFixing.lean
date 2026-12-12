import ExactFormalReduction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace KiwiLean.P3a
open PowerSeries Polynomial

/-- A polynomial Mahler presentation remains polynomial at all iterations. -/
theorem polynomial_mahler_iterate {β : ℕ} (hβ : β ≠ 0) (G : ℤ⟦X⟧) (K : ℤ[X])
    (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ G) (j : ℕ) :
    ∃ Q : ℤ[X], G=(Q:ℤ⟦X⟧)*PowerSeries.expand (β^j) (pow_ne_zero _ hβ) G := by
  induction j with
  | zero => exact ⟨1,by simp⟩
  | succ j ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨Q * K.comp (Polynomial.X^(β^j)),?_⟩
    rw [Polynomial.coe_mul,←poly_coe_expand K (pow_ne_zero j hβ)]
    conv_lhs => rw [hQ]; arg 2; arg 2; rw [hG]
    rw [map_mul,mul_assoc]
    have he := PowerSeries.expand_mul (β^j) (pow_ne_zero j hβ) β hβ G
    rw [←he]
    simp only [pow_succ]

/-- A single positive iterate fixes every primitive root of the given order. -/
theorem exists_iterate_fixing_all_primitive_roots {β n : ℕ}
    (hn : 0 < n) (hcop : β.Coprime n) :
    ∃ j : ℕ, 0 < j ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ n → ζ^(β^j) = ζ := by
  refine ⟨n.totient,Nat.totient_pos.mpr hn,fun ζ hζ => ?_⟩
  have H := Nat.ModEq.pow_totient hcop
  rw [←pow_mod_orderOf,←hζ.eq_orderOf,H]
  rw [hζ.eq_orderOf,pow_mod_orderOf,pow_one]

#print axioms polynomial_mahler_iterate
#print axioms exists_iterate_fixing_all_primitive_roots
end KiwiLean.P3a

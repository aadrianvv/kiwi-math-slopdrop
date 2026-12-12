import EulerRootMultiplicity
import Mathlib.Data.ZMod.Units
namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def finiteMean {G : Type*} [Fintype G] (f : G→ℝ) : ℝ :=
  (∑ g,f g)/(Fintype.card G:ℝ)

/-- Pushing a uniform finite-group average through a surjective
homomorphism preserves uniform averages. -/
theorem finiteMean_comp_surjective {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (φ : G→*H) (hφ : Function.Surjective φ) (f : H→ℝ) :
    finiteMean (fun g => f (φ g)) = finiteMean f := by
  classical
  have E (a : H) : (∑ g : G,f (a*φ g)) = ∑ g : G,f (φ g) := by
    obtain ⟨b,rfl⟩ := hφ a
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft b) (fun g => f (φ g))
  have HE (g : G) : (∑ a : H,f (a*φ g)) = ∑ a : H,f a :=
    Equiv.sum_comp (Equiv.mulRight (φ g)) f
  have hsum : (Fintype.card H:ℝ)*(∑ g : G,f (φ g)) =
      (Fintype.card G:ℝ)*(∑ a : H,f a) := by
    calc
      _ = ∑ a : H,∑ g : G,f (φ g) := by simp
      _ = ∑ a : H,∑ g : G,f (a*φ g) := Finset.sum_congr rfl fun a _ => (E a).symm
      _ = ∑ g : G,∑ a : H,f (a*φ g) := Finset.sum_comm
      _ = _ := by simp [HE]
  unfold finiteMean
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff hG hH).mpr
  linarith

#print axioms finiteMean_comp_surjective
end KiwiLean.P3a

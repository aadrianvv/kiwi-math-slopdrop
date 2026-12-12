import MannGroupedBlock
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
namespace KiwiLean.P3a
open Polynomial IntermediateField
open scoped IntermediateField

theorem primitive_adjoin_finrank (z : ℂ) (m : ℕ) (hm : 0<m) (hz : IsPrimitiveRoot z m) :
    Module.finrank ℚ ℚ⟮z⟯ = m.totient := by
  let : NeZero (m:ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  have hi : IsIntegral ℚ z := ⟨X^m-1,monic_X_pow_sub_C (1:ℚ) hm.ne',by
    simp [hz.pow_eq_one]⟩
  rw [IntermediateField.adjoin.finrank hi,
    ← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hm),natDegree_cyclotomic]

/-- The relative degree in the cyclotomic tower is determined by the
ratio of the two Euler totients. -/
theorem primitive_tower_relative_degree (z : ℂ) (m d k : ℕ)
    (hm : 0<m) (hd : 0<d) (hz : IsPrimitiveRoot z m)
    (hw : IsPrimitiveRoot (z^k) d) :
    (ℚ⟮z^k⟯).relfinrank ℚ⟮z⟯ * d.totient = m.totient := by
  have hle : (ℚ⟮z^k⟯ : IntermediateField ℚ ℂ) ≤ ℚ⟮z⟯ := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z) k
  have H := IntermediateField.finrank_bot_mul_relfinrank hle
  rw [
    primitive_adjoin_finrank _ _ hd hw,primitive_adjoin_finrank _ _ hm hz] at H
  rwa [mul_comm] at H

set_option maxHeartbeats 600000 in
theorem primitive_tower_minpoly_degree (z : ℂ) (m d k : ℕ)
    (hm : 0<m) (hd : 0<d) (hz : IsPrimitiveRoot z m)
    (hw : IsPrimitiveRoot (z^k) d) :
    (minpoly ℚ⟮z^k⟯ z).natDegree * d.totient=m.totient := by
  let K := ℚ⟮z^k⟯
  let L := ℚ⟮z⟯
  have hle : K≤L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z) k
  have he : K⟮z⟯ = IntermediateField.extendScalars hle := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro w hw
      have hwz : w=z := Set.mem_singleton_iff.mp hw
      change w∈L
      rw [hwz]
      exact IntermediateField.mem_adjoin_simple_self ℚ z
    · have hJ : L ≤ (K⟮z⟯).restrictScalars ℚ := by
        apply IntermediateField.adjoin_le_iff.mpr
        intro w hw
        have hwz : w=z := Set.mem_singleton_iff.mp hw
        change w∈K⟮z⟯
        rw [hwz]
        exact IntermediateField.mem_adjoin_simple_self K z
      intro w hw
      exact hJ hw
  have hi : IsIntegral ℚ z := ⟨X^m-1,monic_X_pow_sub_C (1:ℚ) hm.ne',by
    simp [hz.pow_eq_one]⟩
  have hi' : IsIntegral K z := hi.tower_top
  have hD : K.relfinrank L = (minpoly K z).natDegree := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle,←he,IntermediateField.adjoin.finrank hi']
  have H := primitive_tower_relative_degree z m d k hm hd hz hw
  change K.relfinrank L * d.totient=m.totient at H
  rwa [hD] at H

theorem prime_step_minpoly_degree (z : ℂ) (p d : ℕ) (hp : p.Prime) (hd : 0<d)
    (hz : IsPrimitiveRoot z (p*d)) :
    (minpoly ℚ⟮z^p⟯ z).natDegree = if p∣d then p else p-1 := by
  have hg : (p*d).gcd p = p := Nat.gcd_eq_right (dvd_mul_right p d)
  have hw : IsPrimitiveRoot (z^p) d := by
    have H := hz.pow_div_gcd p (by rw [hg]; exact hp.ne_zero)
    rw [hg,Nat.mul_div_cancel_left d hp.pos] at H
    exact H
  have H := primitive_tower_minpoly_degree z (p*d) d p
    (Nat.mul_pos hp.pos hd) hd hz hw
  have hdt := (Nat.totient_pos.mpr hd).ne'
  by_cases h : p∣d
  · rw [ite_eq_left h]
    rw [Nat.totient_mul_of_prime_of_dvd hp h] at H
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hdt) H
  · rw [ite_eq_right h]
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h] at H
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hdt) H

#print axioms prime_step_minpoly_degree
#print axioms primitive_tower_minpoly_degree
#print axioms primitive_tower_relative_degree
end KiwiLean.P3a

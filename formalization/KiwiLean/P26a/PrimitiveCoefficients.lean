module

public import KiwiLean.P26a.ClearDenominators

public section

/-!
# Reduction of a primitive tuple modulo two

Among integral representatives of a projective tuple choose one with
the least absolute value of a fixed nonzero integer coefficient. If
every polynomial vanished modulo two, dividing all coefficients by
two would contradict this minimality.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Lift

noncomputable section

open MvPolynomial

variable {σ J : Type*}

private theorem divisible {p : MvPolynomial σ ℤ} (zero : specialize σ (ZMod 2) p = 0) :
    ∃ q, p = C 2 * q := by
  have eq : MvPolynomial.map (Int.castRingHom (ZMod 2)) p = 0 := by
    apply IsFractionRing.injective _ (Functions σ (ZMod 2))
    rw [map_zero]
    exact zero
  have even (m : σ →₀ ℕ) : (2 : ℤ) ∣ p.coeff m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    change Int.castRingHom (ZMod 2) (p.coeff m) = _
    rw [← coeff_map,eq]
    rfl
  choose c hc using even
  refine ⟨∑ m ∈ p.support, monomial m (c m),?_⟩
  rw [Finset.mul_sum]
  exact p.as_sum.trans (Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial,hc])

private theorem halve {p : J → Functions σ ℚ} {q : J → MvPolynomial σ ℤ}
    (scale : ∃ t, ∀ j, specialize σ ℚ (q j) = t * p j)
    (even : ∀ j, specialize σ (ZMod 2) (q j) = 0) :
    ∃ r : J → MvPolynomial σ ℤ, (∀ j, q j = C 2 * r j) ∧
      ∃ t, ∀ j, specialize σ ℚ (r j) = t * p j := by
  choose r hr using fun j => divisible (even j)
  obtain ⟨t,ht⟩ := scale
  let c := specialize σ ℚ (C 2)
  have nz : c ≠ 0 := (map_ne_zero_iff _ (injective σ)).mpr
    ((map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by decide))
  refine ⟨r,hr,c⁻¹*t,fun j => ?_⟩
  rw [mul_assoc,← ht,hr,map_mul]
  exact (inv_mul_cancel_left₀ nz _).symm

theorem primitive [Finite J] (p : J → Functions σ ℚ) (ne : p ≠ 0) :
    ∃ q : J → MvPolynomial σ ℤ, (∃ j, specialize σ (ZMod 2) (q j) ≠ 0) ∧
      ∃ t, ∀ j, specialize σ ℚ (q j) = t * p j := by
  classical
  obtain ⟨a,b,nz,ha⟩ := clear_denominators p
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have ai : a i ≠ 0 := by
    intro h
    exact (mul_ne_zero nz hi) ((ha i).symm.trans (by rw [h,map_zero]))
  obtain ⟨m,hm⟩ := show ∃ m, (a i).coeff m ≠ 0 from by
    by_contra! h
    exact ai (MvPolynomial.ext _ _ h)
  let P (n : ℕ) := ∃ q : J → MvPolynomial σ ℤ,
    (∃ t, ∀ j, specialize σ ℚ (q j) = t * p j) ∧
      (q i).coeff m ≠ 0 ∧ ((q i).coeff m).natAbs = n
  have exists_min : ∃ n, P n := ⟨_,a,⟨b,ha⟩,hm,rfl⟩
  obtain ⟨q,scale,nonzero,eq⟩ := Nat.find_spec exists_min
  refine ⟨q,?_,scale⟩
  by_contra! even
  obtain ⟨r,hr,hs⟩ := halve scale even
  rw [hr,coeff_C_mul] at nonzero eq
  have lower := Nat.find_min' exists_min
    (show P ((r i).coeff m).natAbs from ⟨r,hs,right_ne_zero_of_mul nonzero,rfl⟩)
  rw [Int.natAbs_mul,show (2 : ℤ).natAbs = 2 from rfl] at eq
  have pos := Int.natAbs_pos.mpr (right_ne_zero_of_mul nonzero)
  omega

#print axioms primitive

end

end KiwiLean.P26a.FaceRing.Lift

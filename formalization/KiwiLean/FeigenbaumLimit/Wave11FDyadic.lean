import KiwiLean.Audit2_5Feigenbaum
import Mathlib.Tactic

namespace KiwiLean.Wave11F
open KiwiLean.Feigenbaum

theorem adj_shift (n m i j : ℕ) :
    Adj n (i+m*2^n) (j+m*2^n) ↔ Adj n i j := by
  induction n generalizing i j with
  | zero =>
    simp only [Adj]
    omega
  | succ n ih =>
    rw [Adj,Adj]
    have H : m*2^(n+1)=(m*2^n)*2 := by rw [pow_succ,Nat.mul_assoc]
    rw [H]
    simp only [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide : 0<2), ih]
    constructor <;> rintro ((h|h)|h) <;> first | exact Or.inr h | exact Or.inl (by omega)

theorem adj_before_level (n i j : ℕ) (hi : i<2^(n+1)) (hj : j<2^(n+1)) :
    Adj (n+1) i j ↔ Adj n i j := by
  constructor
  · intro h
    obtain ⟨k,hk,q,hQ⟩ := (adj_dyadic (n+1) i j).mp h
    have H : k≤n := by
      by_contra! hkn
      have E : k=n+1 := by omega
      subst k
      rcases hQ with ⟨_,h⟩|⟨_,h⟩
      · have H := Nat.mul_le_mul_right (2^(n+1)) (show 1≤q+1 by omega)
        simp only [one_mul] at H
        omega
      · have H := Nat.mul_le_mul_right (2^(n+1)) (show 1≤q+1 by omega)
        simp only [one_mul] at H
        omega
    exact (adj_dyadic n i j).mpr ⟨k,H,q,hQ⟩
  · intro h
    obtain ⟨k,hk,q,hQ⟩ := (adj_dyadic n i j).mp h
    exact (adj_dyadic (n+1) i j).mpr ⟨k,by omega,q,hQ⟩

theorem no_cross_mid (n i j : ℕ) (hi : i<2^n) (hj : 2^n<j) (hj' : j<2^(n+1)) :
    ¬Adj (n+1) i j := by
  intro h
  obtain ⟨k,hk,q,hQ⟩ := (adj_dyadic n i j).mp ((adj_before_level n i j (by
    have H : 2^n≤2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega) hj').mp h)
  let d := 2^k
  have hd : 0<d := by dsimp [d]; positivity
  have Hmid : 2^n=2^(n-k)*d := by
    rw [←pow_add,show n-k+k=n by omega]
  rcases hQ with ⟨hI,hJ⟩|⟨hJ,hI⟩
  · have H₁ : q<2^(n-k) := Nat.lt_of_mul_lt_mul_right (by
      rw [←hI,←Hmid]
      exact hi)
    have H₂ := Nat.mul_le_mul_right d (show q+1≤2^(n-k) by omega)
    have H₃ : (q+1)*d=j := hJ.symm
    rw [H₃,←Hmid] at H₂
    omega
  · have H₁ := Nat.mul_le_mul_right d (show q≤q+1 by omega)
    have H₂ : q*d=j := hJ.symm
    have H₃ : (q+1)*d=i := hI.symm
    rw [H₂,H₃] at H₁
    omega

#print axioms no_cross_mid
end KiwiLean.Wave11F

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped Polynomial

abbrev BiPoly := ℝ[X][X]

noncomputable def uu : BiPoly := C (X : ℝ[X])
noncomputable def vv : BiPoly := X

def Diagonal (p : BiPoly) : Prop :=
  ∀ i j : ℕ, i ≠ j → (p.coeff i).coeff j = 0

noncomputable def coeff2 (p : BiPoly) (i j : ℕ) : ℝ := (p.coeff i).coeff j

@[simp] theorem coeff2_add (p q : BiPoly) (i j : ℕ) :
    coeff2 (p+q) i j = coeff2 p i j + coeff2 q i j := by simp [coeff2]

@[simp] theorem coeff2_sub (p q : BiPoly) (i j : ℕ) :
    coeff2 (p-q) i j = coeff2 p i j - coeff2 q i j := by simp [coeff2]

@[simp] theorem coeff2_vv_succ (p : BiPoly) (i j : ℕ) :
    coeff2 (vv*p) (i+1) j = coeff2 p i j := by simp [coeff2,vv]

@[simp] theorem coeff2_uu_succ (p : BiPoly) (i j : ℕ) :
    coeff2 (uu*p) i (j+1) = coeff2 p i j := by simp [coeff2,uu]

@[simp] theorem coeff2_vv_zero (p : BiPoly) (j : ℕ) :
    coeff2 (vv*p) 0 j = 0 := by simp [coeff2,vv]

@[simp] theorem coeff2_uu_zero (p : BiPoly) (i : ℕ) :
    coeff2 (uu*p) i 0 = 0 := by simp [coeff2,uu]

theorem diagonal_ext {p q : BiPoly} (hp : Diagonal p) (hq : Diagonal q)
    (h : ∀ i, coeff2 p i i = coeff2 q i i) : p = q := by
  ext i j
  by_cases hij : i=j
  · subst j
    exact h i
  · rw [hp i j hij,hq i j hij]

/-- Fink--Speyer, Theorem 9.3: once the localization subdivision
equation and diagonal support are established, the three diagonal
polynomials are equal. This theorem checks only the algebraic step. -/
theorem diagonal_cut_cancel {d s p t : BiPoly}
    (hd : Diagonal d) (hs : Diagonal s) (hp : Diagonal p) (ht : Diagonal t)
    (h : d = (1+vv)*s+(1+uu)*p-(1+vv)*(1+uu)*t) :
    s = t ∧ p = t ∧ d = (1-uu*vv)*t := by
  have h' : d = s+p-t-vv*(uu*t)+vv*(s-t)+uu*(p-t) := by
    rw [h]
    ring
  have hz (a : BiPoly) (ha : Diagonal a) (i j : ℕ) (hij : i ≠ j) :
      coeff2 a i j = 0 := ha _ _ hij
  have sEq : s = t := by
    apply diagonal_ext hs ht
    intro k
    have H := congrArg (fun q => coeff2 q (k+1) k) h'
    simp only [coeff2_add,coeff2_sub,coeff2_vv_succ] at H
    rw [hz d hd _ _ (by omega),hz s hs _ _ (by omega),hz p hp _ _ (by omega),
      hz t ht _ _ (by omega)] at H
    cases k with
    | zero => simp at H; linarith
    | succ k =>
      rw [coeff2_uu_succ,coeff2_uu_succ,coeff2_sub,
        hz t ht (k+1) k (by omega),hz p hp (k+1+1) k (by omega),hz t ht (k+1+1) k (by omega)] at H
      linarith
  have pEq : p = t := by
    apply diagonal_ext hp ht
    intro k
    have H := congrArg (fun q => coeff2 q k (k+1)) h'
    simp only [coeff2_add,coeff2_sub,coeff2_uu_succ] at H
    rw [hz d hd _ _ (by omega),hz s hs _ _ (by omega),hz p hp _ _ (by omega),
      hz t ht _ _ (by omega)] at H
    cases k with
    | zero => simp at H; linarith
    | succ k =>
      rw [coeff2_vv_succ,coeff2_vv_succ,coeff2_uu_succ,coeff2_sub,
        hz t ht _ _ (by omega),hz s hs _ _ (by omega),hz t ht _ _ (by omega)] at H
      linarith
  refine ⟨sEq,pEq,?_⟩
  rw [h,sEq,pEq]
  ring

#print axioms diagonal_cut_cancel
end KiwiLean.Speyer.Structure

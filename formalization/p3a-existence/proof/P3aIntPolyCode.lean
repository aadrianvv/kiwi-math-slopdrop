import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ToFinsupp
import Mathlib.Tactic

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

/-- Finite integer polynomial storage, with zero padding past the last entry.
Trailing zeros are permitted and fieldwise equality is not used. -/
structure IntPolyCode where
  data : List ℤ
  deriving Encodable, DecidableEq

namespace IntPolyCode

def coeff (a : IntPolyCode) (n : ℕ) : ℤ := a.data.getD n 0

def length (a : IntPolyCode) : ℕ := a.data.length

def poly (a : IntPolyCode) : ℤ[X] := ⟨⟨a.data.toFinsupp⟩⟩

@[simp] theorem coeff_poly (a : IntPolyCode) (n : ℕ) : a.poly.coeff n = a.coeff n := rfl

theorem coeff_zero_outside (a : IntPolyCode) {n : ℕ} (hn : a.length ≤ n) : a.coeff n=0 :=
  List.getD_eq_default _ _ hn

def pack (N : ℕ) (f : ℕ → ℤ) : IntPolyCode := ⟨List.ofFn (fun j : Fin N => f j.val)⟩

@[simp] theorem length_pack (N : ℕ) (f : ℕ → ℤ) : (pack N f).length=N := by simp [pack,length]

theorem coeff_pack (N : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    (pack N f).coeff n = if n<N then f n else 0 := by
  by_cases hn : n<N
  · have hh : n < (List.ofFn (fun j : Fin N => f j.val)).length := by simpa using hn
    simp [pack,coeff,hn]
  · have hh : (pack N f).length ≤ n := by simpa using Nat.le_of_not_gt hn
    rw [coeff_zero_outside _ hh,ite_eq_right hn]

theorem coeff_pack_of_support {N : ℕ} (f : ℕ → ℤ) (h : ∀ n≥N,f n=0) (n : ℕ) :
    (pack N f).coeff n = f n := by
  rw [coeff_pack]
  split
  · rfl
  · exact (h n (by omega)).symm

theorem exists_code (P : ℤ[X]) : ∃ a : IntPolyCode, a.poly=P := by
  refine ⟨pack (P.natDegree+1) P.coeff,?_⟩
  ext n
  rw [coeff_poly,coeff_pack_of_support P.coeff
    (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))]

def mon (k : ℕ) (z : ℤ) : IntPolyCode :=
  pack (k+1) (fun n => if n=k then z else 0)

def add (a b : IntPolyCode) : IntPolyCode :=
  pack (max a.length b.length) (fun n => a.coeff n + b.coeff n)

def sub (a b : IntPolyCode) : IntPolyCode :=
  pack (max a.length b.length) (fun n => a.coeff n - b.coeff n)

def convCoeff (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), f i * g (n-i)

theorem coeff_mul_conv (P Q : ℤ[X]) (n : ℕ) :
    (P*Q).coeff n = convCoeff P.coeff Q.coeff n := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

def mul (a b : IntPolyCode) : IntPolyCode :=
  pack (a.length+b.length) (convCoeff a.coeff b.coeff)

def expand (k : ℕ) (a : IntPolyCode) : IntPolyCode :=
  pack (k*a.length+1) (fun n => if k ∣ n then a.coeff (n/k) else 0)

def digit (k j : ℕ) (a : IntPolyCode) : IntPolyCode :=
  pack a.length (fun n => a.coeff (k*n+j))

theorem poly_mon (k : ℕ) (z : ℤ) : (mon k z).poly = Polynomial.monomial k z := by
  ext n
  rw [coeff_poly,mon,coeff_pack_of_support (fun n => if n=k then z else 0)
    (fun n hn => by simp [show n ≠ k by omega]),Polynomial.coeff_monomial]
  by_cases h : k=n
  · simp [h]
  · simp [h,Ne.symm h]

theorem poly_add (a b : IntPolyCode) : (add a b).poly = a.poly+b.poly := by
  ext n
  rw [coeff_poly,Polynomial.coeff_add,coeff_poly,coeff_poly,add,coeff_pack_of_support]
  intro j hj
  rw [coeff_zero_outside _ ((le_max_left _ _).trans hj),coeff_zero_outside _ ((le_max_right _ _).trans hj),add_zero]

theorem poly_sub (a b : IntPolyCode) : (sub a b).poly = a.poly-b.poly := by
  ext n
  rw [coeff_poly,Polynomial.coeff_sub,coeff_poly,coeff_poly,sub,coeff_pack_of_support]
  intro j hj
  rw [coeff_zero_outside _ ((le_max_left _ _).trans hj),coeff_zero_outside _ ((le_max_right _ _).trans hj),sub_self]

theorem poly_mul (a b : IntPolyCode) : (mul a b).poly = a.poly*b.poly := by
  ext n
  rw [coeff_poly,coeff_mul_conv,mul,coeff_pack_of_support]
  · simp only [convCoeff,coeff_poly]
  · intro j hj
    unfold convCoeff
    apply Finset.sum_eq_zero
    intro i hi
    have H := Finset.mem_range.mp hi
    by_cases h : a.length ≤ i
    · simp [coeff_zero_outside _ h]
    · simp [coeff_zero_outside b (show b.length ≤ j-i by omega)]

theorem poly_expand {k : ℕ} (hk : 0 < k) (a : IntPolyCode) :
    (expand k a).poly = Polynomial.expand ℤ k a.poly := by
  ext n
  rw [coeff_poly,Polynomial.coeff_expand hk,coeff_poly,expand,coeff_pack_of_support]
  intro j hj
  by_cases hd : k ∣ j
  · have H : a.length ≤ j/k :=
      (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
    simp [hd,coeff_zero_outside _ H]
  · simp [hd]

theorem coeff_digit {k : ℕ} (hk : 0 < k) (j : ℕ) (a : IntPolyCode) (n : ℕ) :
    (digit k j a).coeff n = a.coeff (k*n+j) := by
  rw [digit,coeff_pack_of_support]
  intro m hm
  exact coeff_zero_outside _ (hm.trans ((Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_right _ _)))

def equal (a b : IntPolyCode) : Bool :=
  decide (∀ n ∈ Finset.range (max a.length b.length), a.coeff n=b.coeff n)

theorem equal_iff (a b : IntPolyCode) : equal a b = true ↔ a.poly=b.poly := by
  rw [equal,decide_eq_true_eq]
  constructor
  · intro h
    ext n
    simp only [coeff_poly]
    by_cases hn : n<max a.length b.length
    · exact h n (Finset.mem_range.mpr hn)
    · have hh := Nat.le_of_not_gt hn
      rw [coeff_zero_outside _ ((le_max_left _ _).trans hh),coeff_zero_outside _ ((le_max_right _ _).trans hh)]
  · intro h n _
    simpa only [coeff_poly] using congrArg (fun P : ℤ[X] => P.coeff n) h

end IntPolyCode

#print axioms IntPolyCode.equal_iff
end KiwiLean.P3a

import KiwiLean.R412.SearchTapeArray
import KiwiLean.R412.SearchTapePackBound
import KiwiLean.R412.SearchLPTapeDot

/-! Rational operations used by the physical chart and output circuits.
Their selectors return stored operands, not re-encoded values; absolute
value and rational division also account for the zero-denominator branch
through the already total binary inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
def lowQ (a b : Fraction) :=
  let v:=leQ a b;(if v.1 then a else b,v.2+2)
def highQ (a b : Fraction) :=
  let v:=leQ a b;(if v.1 then b else a,v.2+2)
def absoluteQ (a : Fraction) :=
  let v:=nonposQ a;(if v.1 then flipQ a else a,v.2+2)
def quotQ (a b : Fraction) :=
  let v:=invQ b;let z:=mulQ a v.1;(z.1,v.2+z.2+3)

theorem lowQ_read {a b : Fraction} (av : a.valid) (bv : b.valid) :
    (lowQ a b).1.read=min a.read b.read ∧ ((lowQ a b).1=a ∨ (lowQ a b).1=b) := by
  by_cases h : a.read≤b.read
  · simp [lowQ,(leQ_read av bv).mpr h,min_eq_left h]
  simp [lowQ,mt (leQ_read av bv).mp h,min_eq_right (le_of_not_ge h)]

theorem highQ_read {a b : Fraction} (av : a.valid) (bv : b.valid) :
    (highQ a b).1.read=max a.read b.read ∧ ((highQ a b).1=a ∨ (highQ a b).1=b) := by
  by_cases h : a.read≤b.read
  · simp [highQ,(leQ_read av bv).mpr h,max_eq_right h]
  simp [highQ,mt (leQ_read av bv).mp h,max_eq_left (le_of_not_ge h)]

theorem absoluteQ_read {a : Fraction} (av : a.valid) :
    (absoluteQ a).1.read=|a.read| ∧ (absoluteQ a).1.width=a.width ∧ (absoluteQ a).1.valid := by
  change (if (nonposQ a).1 then flipQ a else a).read=|a.read| ∧
    (if (nonposQ a).1 then flipQ a else a).width=a.width ∧ (if (nonposQ a).1 then flipQ a else a).valid
  by_cases h : a.read≤0
  · rw [ite_eq_left ((nonposQ_read av).mpr h)]
    exact ⟨(flipQ_read a).trans (abs_of_nonpos h).symm,rfl,av⟩
  rw [ite_eq_right (mt (nonposQ_read av).mp h)]
  exact ⟨(abs_of_nonneg (le_of_not_ge h)).symm,rfl,av⟩

theorem quotQ_read (a b : Fraction) :
    (quotQ a b).1.read=a.read/b.read ∧ CertifiedTape (quotQ a b).1 := by
  refine ⟨?_,certified_product ..⟩
  change (mulQ _ _).1.read=_
  rw [mulQ_read,invQ_read,div_eq_mul_inv]

def cmpCap (w : ℕ) := qUnit w+5*(3*w+2)+9
def quotCap (w : ℕ) := invBill w+qUnit (w+1)+3

theorem select_cost {a b : Fraction} {w : ℕ} (h : a.width≤w) (k : b.width≤w) :
    (lowQ a b).2≤cmpCap w ∧ (highQ a b).2≤cmpCap w := by
  have B:=leQ_work a b h k
  exact ⟨(Nat.add_le_add_right B 2).trans_eq (by unfold cmpCap;omega),
    (Nat.add_le_add_right B 2).trans_eq (by unfold cmpCap;omega)⟩

theorem quotQ_cost {a b : Fraction} {w : ℕ} (h : a.width≤w) (k : b.width≤w) :
    (quotQ a b).1.width≤3*(w+1)+1 ∧ (quotQ a b).2≤quotCap w := by
  have K:=inv_limits b k
  exact ⟨raw_prod_width (h.trans (Nat.le_succ w)) K.1,
    Nat.add_le_add_right (Nat.add_le_add K.2 (mulQ_work a _ (h.trans (Nat.le_succ w)) K.1)) 3⟩

theorem raw_short (a : Fraction) {w : ℕ} (h : a.width≤w) : Short (w+1) a.read := by
  have L : (pack a).1.width≤w+1 := (pack_window a).trans (Nat.succ_le_succ h)
  have D:=pack_digits a
  have v (p : Word) (z : p.length≤w+1) : value p≤2^(w+1) :=
    (value_small p).le.trans (Nat.pow_le_pow_right (by decide) z)
  have Z:=v (pack a).1.bottom ((le_max_right ..).trans L)
  have N:=v (pack a).1.top.word ((le_max_left ..).trans L)
  rw [D.1] at N;rw [D.2] at Z
  refine ⟨Z,?_⟩
  rw [←Int.natCast_natAbs];exact_mod_cast N

#print axioms select_cost
#print axioms quotQ_cost
#print axioms raw_short
end KiwiLean.R412.BitWork

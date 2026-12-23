import KiwiLean.R412.SearchFractionWords
import KiwiLean.R412.SearchStaticHalf

/-! Literal guarded rational words for the integer and half-integer data
in the clock and renderer. Integers arrive as actual unary counters; the
positive and negative rail counters are encoded and binary-subtracted,
rather than being converted by an unmetered rational oracle. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork
def ratioWords (n d : Word) : Fraction:=⟨⟨false,n⟩,d⟩
theorem ratioWords_read (n d : Word) : (ratioWords n d).read=(value n:ℚ)/(value d:ℚ) := by
  change mkRat (value n : ℤ) (value d)=_
  rw [Rat.mkRat_eq_divInt,Rat.divInt_eq_div]
  simp
theorem ratioWords_valid (n d : Word) : (ratioWords n d).valid ↔ 0<value d := Iff.rfl
theorem ratioWords_width (n d : Word) : (ratioWords n d).width=max n.length d.length := rfl
def naturalWire (n : ℕ) :=
  let v:=unaryBits n
  (ratioWords v.1 [true],v.2+v.1.length+4)
def reciprocalWire (n : ℕ) :=
  let v:=unaryBits n
  (ratioWords [true] v.1,v.2+v.1.length+4)
def naturalWireBill (n : ℕ) := (1+n*(25*(n+3)+4))+(n+1)+4
theorem naturalWire_spec (n : ℕ) :
    (naturalWire n).1.read=(n:ℚ) ∧ (naturalWire n).1.valid ∧
    (naturalWire n).1.width≤n+1 ∧ (naturalWire n).2≤naturalWireBill n := by
  have B:=unaryBits_bounds n
  refine ⟨?_,by change 0<1;decide,?_,Nat.add_le_add_right (Nat.add_le_add B.2 B.1) 4⟩
  · simp [naturalWire,ratioWords_read,unaryBits_val,value]
  · change max (unaryBits n).1.length 1≤_;exact max_le B.1 (by omega)
theorem reciprocalWire_spec (n : ℕ) (hn : 0<n) :
    (reciprocalWire n).1.read=1/(n:ℚ) ∧ (reciprocalWire n).1.valid ∧
    (reciprocalWire n).1.width≤n+1 ∧ (reciprocalWire n).2≤naturalWireBill n := by
  have B:=unaryBits_bounds n
  refine ⟨?_,?_,?_,Nat.add_le_add_right (Nat.add_le_add B.2 B.1) 4⟩
  · simp [reciprocalWire,ratioWords_read,unaryBits_val,value]
  · change 0<value (unaryBits n).1; rwa [unaryBits_val]
  · change max 1 (unaryBits n).1.length≤_;exact max_le (by omega) B.1
def halfWire (a : Half) :=
  let u:=unaryBits a.pos
  let v:=unaryBits a.neg
  let s:=difference u.1 v.1
  ((⟨s.1,[false,true]⟩:Fraction),u.2+v.2+s.2+s.1.word.length+6)
theorem halfWire_read (a : Half) : (halfWire a).1.read=a.read := by
  change mkRat (difference (unaryBits a.pos).1 (unaryBits a.neg).1).1.read 2=_
  rw [Rat.mkRat_eq_divInt,Rat.divInt_eq_div,difference_value,unaryBits_val,unaryBits_val]
  simp [Half.read]
def halfWireBill (n : ℕ) := (1+n*(25*(n+3)+4))+(1+n*(25*(n+3)+4))+
    65*((n+1)+(n+1)+1)+(n+1)+6
theorem halfWire_bounds (a : Half) (n : ℕ) (h:a.cap≤n) :
    (halfWire a).1.valid ∧ (halfWire a).1.width≤n+2 ∧ (halfWire a).2≤halfWireBill n := by
  have ha:=max_le_iff.mp h
  have U:=unaryBits_bounds a.pos
  have V:=unaryBits_bounds a.neg
  have Z:=difference_limits (unaryBits a.pos).1 (unaryBits a.neg).1
  have up : (unaryBits a.pos).1.length≤n+1:=U.1.trans (Nat.add_le_add_right ha.1 1)
  have vp : (unaryBits a.neg).1.length≤n+1:=V.1.trans (Nat.add_le_add_right ha.2 1)
  have W:=Z.1.trans (max_le up vp)
  have uk : (unaryBits a.pos).2≤1+n*(25*(n+3)+4) := U.2.trans (by gcongr <;> exact ha.1)
  have vk : (unaryBits a.neg).2≤1+n*(25*(n+3)+4) := V.2.trans (by gcongr <;> exact ha.2)
  have zk : (difference (unaryBits a.pos).1 (unaryBits a.neg).1).2 ≤65*((n+1)+(n+1)+1) :=
    Z.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add up vp) 1))
  refine ⟨by change 0<2;decide,?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add uk vk) zk) W) 6⟩
  change max (difference _ _).1.word.length 2≤n+2
  exact max_le (W.trans (by omega)) (by omega)

#print axioms naturalWire_spec
#print axioms reciprocalWire_spec
#print axioms halfWire_read
#print axioms halfWire_bounds
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

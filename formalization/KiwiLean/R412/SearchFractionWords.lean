import KiwiLean.R412.SearchReducedWord
import KiwiLean.R412.SearchSignedWords

/-! Canonical rational tapes and their real addition/multiplication.
Only the specification reads built-in rationals; the running routines use
signed words, multiplication, comparison, division, and normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

structure Fraction where
  top : Signed
  bottom : Word

def Fraction.read (z : Fraction) : ℚ := mkRat z.top.read (value z.bottom)
def Fraction.width (z : Fraction) : ℕ := max z.top.word.length z.bottom.length
def Fraction.valid (z : Fraction) : Prop := 0<value z.bottom

def pack (z : Fraction) : Fraction × ℕ :=
  let p := reducedPair z.top.word z.bottom
  (⟨⟨z.top.minus,p.1.1⟩,p.1.2⟩,p.2+3)

private theorem num_pack (z : Fraction) :
    (pack z).1.top.read=z.read.num ∧ value (pack z).1.bottom=z.read.den := by
  rcases z with ⟨⟨s,a⟩,b⟩
  let q := mkRat (value a) (value b)
  let p := (reducedPair a b).1
  have H := reduced_equations a b
  change (value p.1:ℤ)=q.num ∧ value p.2=q.den at H
  cases s
  · exact H
  change -(value p.1:ℤ)=(mkRat (-(value a:ℤ)) (value b)).num ∧
    value p.2=(mkRat (-(value a:ℤ)) (value b)).den
  rw [←Rat.neg_mkRat]
  change -(value p.1:ℤ)= -q.num ∧ value p.2=q.den
  exact ⟨congrArg (fun x : ℤ => -x) H.1,H.2⟩

theorem pack_digits (z : Fraction) : value (pack z).1.top.word=z.read.num.natAbs ∧
    value (pack z).1.bottom=z.read.den := by
  have h : (pack z).1.top.read.natAbs=value (pack z).1.top.word := by
    unfold Signed.read; split <;> simp
  rw [(num_pack z).1] at h
  exact ⟨h.symm,(num_pack z).2⟩

theorem pack_read (z : Fraction) : (pack z).1.read=z.read := by
  change mkRat (pack z).1.top.read (value (pack z).1.bottom)=z.read
  rw [(num_pack z).1,(num_pack z).2,Rat.mkRat_self]

theorem pack_valid (z : Fraction) : (pack z).1.valid := by
  change 0<value (pack z).1.bottom
  rw [(num_pack z).2]; exact z.read.den_pos

theorem pack_fits (z : Fraction) {w : ℕ} (ht : z.read.num.natAbs<2^w) (hb : z.read.den<2^w) :
    (pack z).1.width≤w := by
  have P := reduced_compact z.top.word z.bottom
  have hz : (pack z).1.top.read.natAbs=value (pack z).1.top.word := by
    unfold Signed.read; split <;> simp
  rw [(num_pack z).1] at hz
  exact max_le (P.1.width (hz ▸ ht)) (P.2.width ((num_pack z).2 ▸ hb))

theorem pack_work (z : Fraction) : (pack z).2≤500*(z.width+2)^3+3 :=
  Nat.add_le_add_right (reduced_cost z.top.word z.bottom (le_max_left ..) (le_max_right ..)) 3

def scalarTimes (z : Signed) (b : Word) : Signed × ℕ :=
  let p := times z.word b
  (⟨z.minus,p.1⟩,p.2+2)

theorem scalarTimes_read (z : Signed) (b : Word) : (scalarTimes z b).1.read=z.read*value b := by
  rcases z with ⟨s,a⟩; cases s <;> simp [scalarTimes,Signed.read,times_value]

def addQ (a b : Fraction) : Fraction × ℕ :=
  let x := scalarTimes a.top b.bottom
  let y := scalarTimes b.top a.bottom
  let z := addSigned x.1 y.1
  let d := times a.bottom b.bottom
  let v := pack ⟨z.1,d.1⟩
  (v.1,x.2+y.2+z.2+d.2+v.2+6)

theorem addQ_read {a b : Fraction} (ha : a.valid) (hb : b.valid) :
    (addQ a b).1.read=a.read+b.read := by
  change (pack _).1.read=_
  rw [pack_read]
  simp only [Fraction.read,addSigned_value,scalarTimes_read,times_value]
  exact (Rat.mkRat_add_mkRat _ _ ha.ne' hb.ne').symm

theorem addQ_valid (a b : Fraction) : (addQ a b).1.valid := pack_valid _

def mulQ (a b : Fraction) : Fraction × ℕ :=
  let n := timesSigned a.top b.top
  let d := times a.bottom b.bottom
  let v := pack ⟨n.1,d.1⟩
  (v.1,n.2+d.2+v.2+4)

theorem mulQ_read (a b : Fraction) : (mulQ a b).1.read=a.read*b.read := by
  change (pack _).1.read=_
  rw [pack_read]
  simp only [Fraction.read,timesSigned_value,times_value,Rat.mkRat_mul_mkRat]

theorem mulQ_valid (a b : Fraction) : (mulQ a b).1.valid := pack_valid _

#print axioms pack_read
#print axioms pack_fits
#print axioms addQ_read
#print axioms mulQ_read
end KiwiLean.R412.BitWork

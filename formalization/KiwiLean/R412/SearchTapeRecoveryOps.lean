import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.RationalRecovery

/-! Continued-fraction recovery never constructs a large integer by iterating
up to its numerical value. The integer part is a signed bit-division, and the
backward affine step multiplies a stored denominator by an actual word. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def floorN (x : Fraction) :=
  let z:=floorQ x
  (if z.1.minus then [] else z.1.word,z.2+2)

theorem floorN_read {x : Fraction} (h : x.valid) : value (floorN x).1=⌊x.read⌋₊ := by
  rw [←Int.floor_toNat,←floorQ_read h]
  change value (if (floorQ x).1.minus then [] else (floorQ x).1.word)=(floorQ x).1.read.toNat
  generalize (floorQ x).1=z
  rcases z with ⟨s,a⟩; cases s <;> simp [Signed.read,value]

theorem floorN_work {w : ℕ} (x : Fraction) (h : x.width≤w) :
    (floorN x).1.length≤w+2 ∧ (floorN x).2≤200*(w+2)^2+2 := by
  obtain ⟨l,c⟩:=floorQ_limits x h
  refine ⟨?_,Nat.add_le_add_right c 2⟩
  change (if (floorQ x).1.minus then [] else (floorQ x).1.word).length≤w+2
  split <;> simp_all

def shiftNat (k : Word) (x : Fraction) :=
  let p:=times x.bottom k; let a:=addSigned ⟨false,p.1⟩ x.top; let t:=pack ⟨a.1,x.bottom⟩
  (t.1,p.2+a.2+t.2+5)

theorem shiftNat_read (k : Word) {x : Fraction} (hx : x.valid) :
    (shiftNat k x).1.read=(value k:ℚ)+x.read := by
  change (pack _).1.read=_
  rw [pack_read]
  let f : Signed:=⟨false,(times x.bottom k).1⟩
  have N : (addSigned f x.top).1.read=((value x.bottom*value k:ℕ):ℤ)+x.top.read := by
    rw [addSigned_value]; change (value (times x.bottom k).1:ℤ)+_= _; rw [times_value]
  change mkRat (addSigned f x.top).1.read (value x.bottom)=(value k:ℚ)+mkRat x.top.read (value x.bottom)
  rw [N,Rat.mkRat_eq_div,Rat.mkRat_eq_div]; push_cast
  have z : (value x.bottom:ℚ)≠0 := by exact_mod_cast hx.ne'
  field_simp [z]

theorem shiftNat_ok (k : Word) (x : Fraction) : CertifiedTape (shiftNat k x).1 :=
  certified_pack _

/-- Linear extra *length* per backward step (in contrast with the coarser
factor-three bound for products of equally large generic fractions). -/
theorem shiftNat_width (k : Word) (x : Fraction) :
    (shiftNat k x).1.width≤x.width+2*k.length+2 := by
  let p:=times x.bottom k; let a:=addSigned ⟨false,p.1⟩ x.top
  have P : p.1.length≤x.width+2*k.length := (times_size ..).1.trans
    (Nat.add_le_add_right (le_max_right ..) _)
  have A : a.1.word.length≤x.width+2*k.length+1 := (addSigned_limits ..).1.trans
    (Nat.add_le_add_right (max_le P ((le_max_left ..).trans (Nat.le_add_right ..))) 1)
  have B : x.bottom.length≤x.width := le_max_right ..
  let q : Fraction:=⟨a.1,x.bottom⟩
  have Q : q.width≤x.width+2*k.length+1 := max_le A (by change x.bottom.length≤_; omega)
  exact (pack_window q).trans (Nat.succ_le_succ Q)

def shiftBudget (w : ℕ) := 1+w*(100*(w+w+2))+70*(4*w+1)+(500*(3*w+3)^3+3)+5

theorem shiftNat_work {w : ℕ} (k : Word) (x : Fraction) (hk : k.length≤w) (hx : x.width≤w) :
    (shiftNat k x).2≤shiftBudget w := by
  let p:=times x.bottom k; let a:=addSigned ⟨false,p.1⟩ x.top; let q : Fraction:=⟨a.1,x.bottom⟩
  have X : x.bottom.length≤w := (le_max_right ..).trans hx
  have Y : x.top.word.length≤w := (le_max_left ..).trans hx
  have P : p.1.length≤3*w := (times_size ..).1.trans (by omega)
  have PC : p.2≤1+w*(100*(w+w+2)) := (times_size ..).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (by omega))) 1)
  have A : a.1.word.length≤3*w+1 := (addSigned_limits ..).1.trans
    (Nat.add_le_add_right (max_le P (by omega)) 1)
  have C : a.2≤70*(4*w+1) := (addSigned_limits ..).2.trans
    (Nat.mul_le_mul_left _ (show p.1.length+x.top.word.length+1≤4*w+1 by omega))
  have Q : q.width≤3*w+1 := max_le A (by change x.bottom.length≤_; omega)
  have F := (pack_work q).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show q.width+2≤3*w+3 by omega) _)) 3)
  change p.2+a.2+(pack q).2+5≤shiftBudget w; unfold shiftBudget; omega

def natFrac (k : Word) := pack (integral k)
theorem natFrac_read (k : Word) : (natFrac k).1.read=(value k:ℚ) :=
  (pack_read _).trans (integral_read k)

def gapInverse (x : Fraction) (k : Word) :=
  let g:=addQ x (flipQ (integral k)); let v:=invQ g.1
  (v.1,g.2+v.2+3)

theorem gapInverse_read {x : Fraction} (hx : x.valid) (k : Word) :
    (gapInverse x k).1.read=1/(x.read-(value k:ℚ)) := by
  change (invQ _).1.read=_
  rw [invQ_read,addQ_read hx (show (flipQ (integral k)).valid from integral_valid k),flipQ_read,integral_read,one_div,sub_eq_add_neg]

#print axioms shiftNat_read
#print axioms shiftNat_width
#print axioms shiftNat_work
#print axioms gapInverse_read
end KiwiLean.R412.BitWork

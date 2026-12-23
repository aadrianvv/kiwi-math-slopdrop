import KiwiLean.R412.SearchFractionCharge

/-! Constructors used at comparisons, rational rank-one rounding, and
back substitution. Zero inversion is the usual total rational inversion
and a negative quotient with nonzero remainder rounds down one more. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def flipQ (z : Fraction) : Fraction := ⟨⟨!z.top.minus,z.top.word⟩,z.bottom⟩

theorem flipQ_read (z : Fraction) : (flipQ z).read= -z.read := by
  rcases z with ⟨⟨s,a⟩,b⟩
  cases s <;> simp [flipQ,Fraction.read,Signed.read,Rat.neg_mkRat]

def nonposQ (z : Fraction) : Bool×ℕ :=
  let t := trim z.top.word
  (z.top.minus || t.1.isEmpty,t.2+3)

theorem nonposQ_read {z : Fraction} (h : z.valid) : (nonposQ z).1=true ↔ z.read≤0 := by
  have hd : (0:ℚ)<value z.bottom := by exact_mod_cast h
  have nz : z.read≤0 ↔ z.top.read≤0 := by
    unfold Fraction.read
    rw [Rat.mkRat_eq_div,div_le_iff₀ hd,zero_mul,Int.cast_nonpos]
  rw [nz]
  rcases z with ⟨⟨s,a⟩,b⟩
  cases s <;> simp [nonposQ,Signed.read,trim_empty]

theorem nonposQ_work (z : Fraction) : (nonposQ z).2≤4+5*z.width := by
  change (trim z.top.word).2+3≤_
  rw [(trim_val _).2]
  have h : z.top.word.length≤z.width := le_max_left ..
  omega

def leQ (x y : Fraction) : Bool×ℕ :=
  let t := addQ x (flipQ y)
  let c := nonposQ t.1
  (c.1,t.2+c.2+3)

theorem leQ_read {x y : Fraction} (hx : x.valid) (hy : y.valid) :
    (leQ x y).1=true ↔ x.read≤y.read := by
  change (nonposQ _).1=true ↔ _
  rw [nonposQ_read (addQ_valid ..),addQ_read hx (show (flipQ y).valid from hy),flipQ_read]
  constructor <;> intro H <;> linarith

def invQ (x : Fraction) : Fraction×ℕ := pack ⟨⟨x.top.minus,x.bottom⟩,x.top.word⟩

theorem invQ_read (x : Fraction) : (invQ x).1.read=x.read⁻¹ := by
  rcases x with ⟨⟨s,a⟩,b⟩
  rw [invQ,pack_read]
  cases s <;> simp [Fraction.read,Signed.read,Rat.mkRat_eq_div,inv_div,neg_div]

def floorQ (z : Fraction) : Signed×ℕ :=
  let p := divide z.bottom z.top.word
  let t := trim p.1.2
  if z.top.minus && !t.1.isEmpty then
    let x := plus p.1.1 [true]
    (⟨true,x.1⟩,p.2+t.2+x.2+5)
  else (⟨z.top.minus,p.1.1⟩,p.2+t.2+4)

private theorem roundValues (a b q r : ℕ) (hp : 0<b) (e : a=b*q+r) (lt : r<b) :
    ⌊(a:ℚ)/b⌋=(q:ℤ) ∧
    ⌊(-(a:ℚ))/b⌋=(if r=0 then -(q:ℤ) else -((q:ℤ)+1)) := by
  have E : (a:ℚ)=(b:ℚ)*q+r := by exact_mod_cast e
  have L : (r:ℚ)<b := by exact_mod_cast lt
  have P : (0:ℚ)<b := by exact_mod_cast hp
  constructor
  · apply Int.floor_eq_iff.mpr; constructor
    · apply (le_div_iff₀ P).mpr; push_cast; nlinarith [Nat.cast_nonneg (α:=ℚ) r]
    apply (div_lt_iff₀ P).mpr; push_cast; nlinarith
  split
  next hz =>
    subst r; simp only [Nat.cast_zero,add_zero] at E
    apply Int.floor_eq_iff.mpr; constructor
    · apply (le_div_iff₀ P).mpr; push_cast; nlinarith
    apply (div_lt_iff₀ P).mpr; push_cast; nlinarith
  next hn =>
    have R : (0:ℚ)<r := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply Int.floor_eq_iff.mpr; constructor
    · apply (le_div_iff₀ P).mpr; push_cast; nlinarith
    apply (div_lt_iff₀ P).mpr; push_cast; nlinarith

theorem floorQ_read {z : Fraction} (h : z.valid) : (floorQ z).1.read=⌊z.read⌋ := by
  rcases z with ⟨⟨s,a⟩,b⟩
  change 0<value b at h
  let p := divide b a
  let r := value p.1.2
  let q := value p.1.1
  obtain ⟨E,L⟩ := divide_spec b a h
  have H := roundValues (value a) (value b) q r h E L
  have em : (trim p.1.2).1.isEmpty=true ↔ r=0 := by simpa using trim_empty p.1.2
  cases s
  · change (q:ℤ)=⌊mkRat (value a) (value b)⌋
    rw [Rat.mkRat_eq_div]; exact H.1.symm
  by_cases Z : r=0
  · have zz := em.mpr Z
    simp only [floorQ,show (trim (divide b a).1.2).1.isEmpty=true from zz,
      Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false,Signed.read,ite_true,Fraction.read]
    rw [Rat.mkRat_eq_div]; push_cast
    simpa [Z] using H.2.symm
  have zz : (trim p.1.2).1.isEmpty=false := Bool.eq_false_iff.mpr (fun z => Z (em.mp z))
  simp only [floorQ,show (trim (divide b a).1.2).1.isEmpty=false from zz,
    Bool.not_false,Bool.and_true,ite_true,Signed.read,Fraction.read]
  rw [plus_value,Rat.mkRat_eq_div]
  simpa [value,Z,q] using H.2.symm

#print axioms nonposQ_read
#print axioms leQ_read
#print axioms invQ_read
#print axioms floorQ_read
end KiwiLean.R412.BitWork

import KiwiLean.R412.SearchFractionWords

/-! Uniform actual word-step bounds. The semantic bound on a partial rational
sum only enters through canonical tapes; the cost of making this tape, even
when the unreduced numerator is large, is accounted for first. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def qUnit (w : ℕ) := 40000*(w+2)^3

private theorem tcap {w : ℕ} (a b : Word) (ha : a.length≤w) (hb : b.length≤w) :
    (times a b).1.length≤3*w ∧ (times a b).2≤1+w*(100*(w+w+2)) := by
  have H := times_size a b
  exact ⟨H.1.trans (by omega),H.2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (by omega))) 1)⟩

private theorem capPack {p : Fraction} {m : ℕ} (h : p.width≤m) :
    (pack p).2≤500*(m+2)^3+3 := (pack_work p).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) 3)

theorem addQ_work {w : ℕ} (a b : Fraction) (ha : a.width≤w) (hb : b.width≤w) :
    (addQ a b).2≤qUnit w := by
  let x := scalarTimes a.top b.bottom
  let y := scalarTimes b.top a.bottom
  let z := addSigned x.1 y.1
  let d := times a.bottom b.bottom
  let p : Fraction := ⟨z.1,d.1⟩
  have atp : a.top.word.length≤w := (le_max_left ..).trans ha
  have ab : a.bottom.length≤w := (le_max_right ..).trans ha
  have btp : b.top.word.length≤w := (le_max_left ..).trans hb
  have bb : b.bottom.length≤w := (le_max_right ..).trans hb
  have X := tcap _ _ atp bb; have Y := tcap _ _ btp ab
  have D := tcap _ _ ab bb; have Z := addSigned_limits x.1 y.1
  have xw : x.1.word.length≤3*w := X.1
  have yw : y.1.word.length≤3*w := Y.1
  have zw : z.1.word.length≤3*w+1 := Z.1.trans (Nat.add_le_add_right (max_le xw yw) 1)
  have xc : x.2≤(1+w*(100*(w+w+2)))+2 := Nat.add_le_add_right X.2 2
  have yc : y.2≤(1+w*(100*(w+w+2)))+2 := Nat.add_le_add_right Y.2 2
  have zc : z.2≤70*(6*w+1) := Z.2.trans (Nat.mul_le_mul_left _ (by omega))
  have dc : d.2≤1+w*(100*(w+w+2)) := D.2
  have pc := capPack (p:=p) (m:=3*w+1) (max_le zw (D.1.trans (Nat.le_succ _)))
  change x.2+y.2+z.2+d.2+(pack p).2+6≤_
  unfold qUnit; nlinarith

theorem mulQ_work {w : ℕ} (a b : Fraction) (ha : a.width≤w) (hb : b.width≤w) :
    (mulQ a b).2≤qUnit w := by
  let x := timesSigned a.top b.top
  let d := times a.bottom b.bottom
  let p : Fraction := ⟨x.1,d.1⟩
  have X := tcap a.top.word b.top.word ((le_max_left ..).trans ha) ((le_max_left ..).trans hb)
  have D := tcap a.bottom b.bottom ((le_max_right ..).trans ha) ((le_max_right ..).trans hb)
  have xc : x.2≤1+w*(100*(w+w+2))+3 := Nat.add_le_add_right X.2 3
  have dc : d.2≤1+w*(100*(w+w+2)) := D.2
  have pc := capPack (p:=p) (m:=3*w) (max_le X.1 D.1)
  change x.2+d.2+(pack p).2+4≤_
  unfold qUnit; nlinarith

/-- Unlike a bare magnitude bound on rationals, this controls the tape
that the actual next operation reads. -/
def Within (w : ℕ) (q : ℚ) : Prop := q.num.natAbs<2^w ∧ q.den<2^w

theorem addQ_width {a b : Fraction} {w : ℕ} (ha : a.valid) (hb : b.valid)
    (h : Within w (a.read+b.read)) : (addQ a b).1.width≤w := by
  let p : Fraction := ⟨(addSigned (scalarTimes a.top b.bottom).1 (scalarTimes b.top a.bottom).1).1,
    (times a.bottom b.bottom).1⟩
  change (pack p).1.width≤w
  have hv : p.read=a.read+b.read := (pack_read _).symm.trans (addQ_read ha hb)
  exact pack_fits p (hv ▸ h.1) (hv ▸ h.2)

theorem mulQ_width {a b : Fraction} {w : ℕ}
    (h : Within w (a.read*b.read)) : (mulQ a b).1.width≤w := by
  let p : Fraction := ⟨(timesSigned a.top b.top).1,(times a.bottom b.bottom).1⟩
  have hv : p.read=a.read*b.read := (pack_read _).symm.trans (mulQ_read a b)
  exact pack_fits p (hv ▸ h.1) (hv ▸ h.2)

#print axioms addQ_work
#print axioms mulQ_work
#print axioms addQ_width
end KiwiLean.R412.BitWork

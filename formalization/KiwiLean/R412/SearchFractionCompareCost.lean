import KiwiLean.R412.SearchFractionOrder

/-! Charges for comparisons and flooring also apply when the arguments
have opposite signs and a large common denominator. No bound on a
comparison's temporary numerator is supplied by the caller. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

theorem trim_length (w : Word) : (trim w).1.length≤w.length := trim_width w (value_small w)

theorem reduced_length (a b : Word) : (reducedPair a b).1.1.length≤a.length ∧
    (reducedPair a b).1.2.length≤max 1 b.length := by
  unfold reducedPair; dsimp only
  split
  · exact ⟨Nat.zero_le _,le_max_left ..⟩
  let t := (trim b).1
  let g := (common a t).1
  have n := (trim_length (divide g a).1.1).trans (divide_length g a).1.le
  have d := (trim_length (divide g t).1.1).trans (divide_length g t).1.le
  exact ⟨n,(d.trans (trim_length b)).trans (le_max_right ..)⟩

theorem pack_window (z : Fraction) : (pack z).1.width≤z.width+1 := by
  have H := reduced_length z.top.word z.bottom
  have A : z.top.word.length≤z.width := le_max_left ..
  have B : z.bottom.length≤z.width := le_max_right ..
  change max (reducedPair z.top.word z.bottom).1.1.length (reducedPair z.top.word z.bottom).1.2.length≤_
  omega

theorem raw_sum_width {a b : Fraction} {w : ℕ} (ha : a.width≤w) (hb : b.width≤w) :
    (addQ a b).1.width≤3*w+2 := by
  have tx : a.top.word.length≤w := (le_max_left ..).trans ha
  have ty : b.top.word.length≤w := (le_max_left ..).trans hb
  have dx : a.bottom.length≤w := (le_max_right ..).trans ha
  have dy : b.bottom.length≤w := (le_max_right ..).trans hb
  let x := scalarTimes a.top b.bottom; let y := scalarTimes b.top a.bottom
  have X : x.1.word.length≤3*w := (times_size a.top.word b.bottom).1.trans (by omega)
  have Y : y.1.word.length≤3*w := (times_size b.top.word a.bottom).1.trans (by omega)
  have Z : (addSigned x.1 y.1).1.word.length≤3*w+1 := (addSigned_limits ..).1.trans
    (Nat.add_le_add_right (max_le X Y) 1)
  have D : (times a.bottom b.bottom).1.length≤3*w := (times_size ..).1.trans (by omega)
  let p : Fraction := ⟨(addSigned x.1 y.1).1,(times a.bottom b.bottom).1⟩
  have C : p.width≤3*w+1 := max_le Z (D.trans (Nat.le_succ _))
  exact (pack_window p).trans (Nat.succ_le_succ C)

theorem raw_prod_width {a b : Fraction} {w : ℕ} (ha : a.width≤w) (hb : b.width≤w) :
    (mulQ a b).1.width≤3*w+1 := by
  have tx : a.top.word.length≤w := (le_max_left ..).trans ha
  have ty : b.top.word.length≤w := (le_max_left ..).trans hb
  have dx : a.bottom.length≤w := (le_max_right ..).trans ha
  have dy : b.bottom.length≤w := (le_max_right ..).trans hb
  let p : Fraction := ⟨(timesSigned a.top b.top).1,(times a.bottom b.bottom).1⟩
  have T : (timesSigned a.top b.top).1.word.length≤3*w := (times_size a.top.word b.top.word).1.trans (by omega)
  have D : (times a.bottom b.bottom).1.length≤3*w := (times_size ..).1.trans (by omega)
  have C : p.width≤3*w := max_le T D
  exact (pack_window p).trans (Nat.succ_le_succ C)

theorem leQ_work {w : ℕ} (a b : Fraction) (ha : a.width≤w) (hb : b.width≤w) :
    (leQ a b).2≤qUnit w+5*(3*w+2)+7 := by
  let t := addQ a (flipQ b)
  have tc : t.2≤qUnit w := addQ_work _ _ ha hb
  have tw : t.1.width≤3*w+2 := raw_sum_width ha (show (flipQ b).width≤w from hb)
  have nc := nonposQ_work t.1
  change (nonposQ t.1).2≤4+5*t.1.width at nc
  change t.2+(nonposQ t.1).2+3≤_
  omega

theorem floorQ_limits {w : ℕ} (z : Fraction) (h : z.width≤w) :
    (floorQ z).1.word.length≤w+2 ∧ (floorQ z).2≤200*(w+2)^2 := by
  let a := z.top.word; let b := z.bottom; let p := divide b a; let t := trim p.1.2
  have ha : a.length≤w := (le_max_left ..).trans h
  have hb : b.length≤w := (le_max_right ..).trans h
  have dl : p.1.1.length≤w := (divide_length b a).1.le.trans ha
  have rl : p.1.2.length≤w+w := (divide_length b a).2.trans (Nat.add_le_add ha hb)
  have dc : p.2≤1+w*(30*(w+w+2)) := (divide_work ..).trans
    (Nat.add_le_add_left (Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (by omega))) 1)
  have tc : t.2≤1+5*(w+w) := (trim_val _).2.le.trans (by omega)
  have ac := plus_size p.1.1 [true]
  have al : (plus p.1.1 [true]).1.length=max p.1.1.length 1+1 := ac.1
  have ax : (plus p.1.1 [true]).2≤25*(p.1.1.length+1+1) := ac.2
  unfold floorQ; dsimp only; split
  · refine ⟨al.le.trans (by omega),?_⟩
    change p.2+t.2+(plus p.1.1 [true]).2+5≤_
    nlinarith
  exact ⟨dl.trans (by omega),by change p.2+t.2+4≤_; nlinarith⟩

#print axioms raw_sum_width
#print axioms leQ_work
#print axioms floorQ_limits
end KiwiLean.R412.BitWork

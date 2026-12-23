import KiwiLean.R412.SearchCommonWord

/-! A rational normalization really divides the two stored words by the
computed common divisor and trims the resulting tapes. This is a bit
procedure, with no rational-number operations in its implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def reducedPair (a b : Word) : (Word×Word)×ℕ :=
  let t := trim b
  if t.1.isEmpty then (([],[true]),t.2+3) else
  let g := common a t.1
  let p := divide g.1 a
  let q := divide g.1 t.1
  let y := trim p.1.1
  let z := trim q.1.1
  ((y.1,z.1),t.2+g.2+p.2+q.2+y.2+z.2+9)

theorem reduced_equations (a b : Word) :
    let q := mkRat (value a) (value b)
    let p := (reducedPair a b).1
    (value p.1:ℤ)=q.num ∧ value p.2=q.den := by
  let t := trim b
  have bt : value t.1=value b := (trim_val b).1
  by_cases hb : value b=0
  · have tz := (trim_empty b).mpr hb
    simp [reducedPair,tz,hb,value]
  have tn : (trim b).1≠[] := by intro e; exact hb ((trim_empty b).mp e)
  have nz : (trim b).1.isEmpty=false := by simpa using tn
  let g := (common a t.1).1
  have gv : value g=(value b).gcd (value a) := (common_value a t.1).trans (by rw [bt,Nat.gcd_comm])
  have gp : 0<value g := gv ▸ Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb)
  have y := ((trim_val (divide g a).1.1).1.trans (divide_exact g a gp).1)
  have z := ((trim_val (divide g t.1).1.1).1.trans (divide_exact g t.1 gp).1)
  simp only [reducedPair,nz,Bool.false_eq_true,ite_false]
  change ((value (trim (divide g a).1.1).1:ℤ)=(mkRat (value a) (value b)).num ∧
    value (trim (divide g t.1).1.1).1=(mkRat (value a) (value b)).den)
  rw [y,z,bt,gv,Rat.num_mkRat,Rat.den_mkRat]
  simp [hb]

theorem reduced_compact (a b : Word) :
    Compact (reducedPair a b).1.1 ∧ Compact (reducedPair a b).1.2 := by
  unfold reducedPair
  dsimp only
  split
  · exact ⟨Or.inl rfl,Or.inr (show 2^0≤value [true] by decide)⟩
  exact ⟨compact_trim _,compact_trim _⟩

theorem reduced_cost {w : ℕ} (a b : Word) (ha : a.length≤w) (hb : b.length≤w) :
    (reducedPair a b).2≤500*(w+2)^3 := by
  let t := trim b
  have bt : t.1.length≤w := trim_width b ((value_small _).trans_le (Nat.pow_le_pow_right (by decide) hb))
  have tc : t.2≤1+5*w := (trim_val b).2.le.trans (by omega)
  let g := common a t.1
  have G := common_limits a t.1 ha bt
  change g.1.length≤w ∧ g.2≤300*(w+2)^3 at G
  let p := divide g.1 a
  let q := divide g.1 t.1
  have dv (v : Word) (hv : v.length≤w) : (divide g.1 v).2≤1+w*(30*(w+w+2)) :=
    (divide_work ..).trans (Nat.add_le_add_left
      (Nat.mul_le_mul hv (Nat.mul_le_mul_left _ (by have := G.1; omega))) _)
  have pc := dv a ha; have qc := dv t.1 bt
  have l1 : p.1.1.length≤w := (divide_length g.1 a).1.le.trans ha
  have l2 : q.1.1.length≤w := (divide_length g.1 t.1).1.le.trans bt
  have f1 : (trim p.1.1).2≤1+5*w := (trim_val _).2.le.trans (by omega)
  have f2 : (trim q.1.1).2≤1+5*w := (trim_val _).2.le.trans (by omega)
  unfold reducedPair
  dsimp only
  split
  · change t.2+3≤_; nlinarith
  change t.2+g.2+p.2+q.2+(trim p.1.1).2+(trim q.1.1).2+9≤_
  change p.2≤_ at pc; change q.2≤_ at qc
  have gc := G.2
  nlinarith

#print axioms reduced_equations
#print axioms reduced_compact
#print axioms reduced_cost
end KiwiLean.R412.BitWork

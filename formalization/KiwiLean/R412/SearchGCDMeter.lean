import KiwiLean.R412.SearchBitGCD

/-! Explicit charges for each Euclidean step, including trimming and both
complete long divisions. In particular writing untrimmed intermediate
remainders is also charged, even for unlucky quotient digits. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def euclidUnit (w : ℕ) := 200*(w+2)^2

theorem euclid_limits (k w : ℕ) (a b : Word) (ha : a.length≤w) (hb : b.length≤w) :
    (euclid k a b).1.length≤w ∧ (euclid k a b).2≤1+k*euclidUnit w := by
  induction k generalizing a b with
  | zero => simp [euclid,ha]
  | succ k ih =>
    let t := trim b
    have bt : value t.1=value b := (trim_val b).1
    have bc : value b<2^w := (value_small b).trans_le (Nat.pow_le_pow_right (by decide) hb)
    have tw : t.1.length≤w := trim_width b bc
    have tc : t.2≤1+5*w := (trim_val b).2.le.trans (by omega)
    rw [euclid]
    split
    · refine ⟨ha,?_⟩
      change t.2+1≤1+(k+1)*euclidUnit w
      rw [Nat.succ_mul]; unfold euclidUnit; nlinarith [Nat.zero_le (k*(200*(w+2)^2))]
    next h =>
      have hn : (trim b).1≠[] := by intro e; simp [e] at h
      have hp : 0<value t.1 := by rw [bt]; exact Nat.pos_of_ne_zero (fun e => hn ((trim_empty b).mpr e))
      let u := divide t.1 a
      let r := trim u.1.2
      have uc : u.2≤1+w*(30*(w+w+2)) := (divide_work ..).trans
        (Nat.add_le_add_left (Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (by omega))) _)
      have ul : u.1.2.length≤w+w := (divide_length ..).2.trans (Nat.add_le_add ha tw)
      have rc : r.2≤1+5*(w+w) := (trim_val _).2.le.trans (by omega)
      have rv := (divide_spec t.1 a hp).2
      have small : value u.1.2<2^w := rv.trans (bt ▸ bc)
      have rwid : r.1.length≤w := trim_width u.1.2 small
      dsimp only
      split
      · refine ⟨tw,?_⟩
        change t.2+u.2+r.2+2 ≤ _
        rw [Nat.succ_mul]; unfold euclidUnit
        nlinarith [Nat.zero_le (k*(w+2)^2)]
      next h' =>
        have rn : r.1≠[] := by intro e; simp [show (trim (divide (trim b).1 a).1.2).1=[] from e] at h'
        have rp : 0<value r.1 := Nat.pos_of_ne_zero (fun e => rn ((trim_empty u.1.2).mpr ((trim_val _).1.symm.trans e)))
        let v := divide r.1 t.1
        let s := trim v.1.2
        have rcap : value r.1<2^w := (trim_val u.1.2).1.le.trans_lt small
        have vm : value v.1.2<2^w := (divide_spec r.1 t.1 rp).2.trans rcap
        have sw : s.1.length≤w := trim_width v.1.2 vm
        have vc : v.2≤1+w*(30*(w+w+2)) := (divide_work ..).trans (Nat.add_le_add_left
          (Nat.mul_le_mul tw (Nat.mul_le_mul_left _ (by omega))) _)
        have vl : v.1.2.length≤w+w := (divide_length ..).2.trans (Nat.add_le_add tw rwid)
        have sc : s.2≤1+5*(w+w) := (trim_val _).2.le.trans (by omega)
        have C := ih r.1 s.1 rwid sw
        refine ⟨C.1,?_⟩
        have old := C.2
        change t.2+u.2+r.2+v.2+s.2+(euclid k r.1 s.1).2+4 ≤ 1+(k+1)*euclidUnit w
        rw [Nat.succ_mul]; unfold euclidUnit at *; nlinarith

theorem euclid_work (k w : ℕ) (a b : Word) (ha : a.length≤w) (hb : b.length≤w) :
    (euclid k a b).2≤1+k*euclidUnit w := (euclid_limits k w a b ha hb).2

#print axioms euclid_limits
end KiwiLean.R412.BitWork

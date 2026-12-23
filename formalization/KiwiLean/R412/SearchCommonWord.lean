import KiwiLean.R412.SearchGCDMeter

/-! GCD of two arbitrary (not ordered) little-endian bit strings.
The comparison and every length scan are charged explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def common (a b : Word) : Word × ℕ :=
  let w := max a.length b.length
  let s := subtract a b
  let g := if s.1.2 then euclid w b a else euclid w a b
  (g.1,a.length+b.length+s.2+g.2+6)

theorem common_value (a b : Word) : value (common a b).1=(value a).gcd (value b) := by
  let w := max a.length b.length
  have ba : value a<2^w := (value_small _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have bb : value b<2^w := (value_small _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  let s := subtract a b
  have H := (subtract_correct a b).1
  change (s.1.2=true ↔ value a<value b) at H
  change value (if s.1.2 then euclid w b a else euclid w a b).1=_
  cases k : s.1.2
  · have ord : value b≤value a := le_of_not_gt (fun z => by have := H.mpr z; simp [k] at this)
    exact euclid_correct w a b ord ba
  exact (euclid_correct w b a (H.mp k).le bb).trans (Nat.gcd_comm ..)

theorem common_limits {w : ℕ} (a b : Word) (ha : a.length≤w) (hb : b.length≤w) :
    (common a b).1.length≤w ∧ (common a b).2≤300*(w+2)^3 := by
  let n := max a.length b.length
  have nw : n≤w := max_le ha hb
  have hz : (subtract a b).2=1+20*n := (ripple_size ..).2
  have z1 := euclid_limits n w a b ha hb
  have z2 := euclid_limits n w b a hb ha
  have step : n*euclidUnit w≤w*euclidUnit w := Nat.mul_le_mul_right _ nw
  unfold common
  dsimp only
  split
  · refine ⟨z2.1,?_⟩
    change a.length+b.length+(subtract a b).2+(euclid n b a).2+6≤_
    have ht := z2.2.trans (Nat.add_le_add_left step 1)
    rw [hz]; dsimp only [euclidUnit] at ht; nlinarith
  · refine ⟨z1.1,?_⟩
    change a.length+b.length+(subtract a b).2+(euclid n a b).2+6≤_
    have ht := z1.2.trans (Nat.add_le_add_left step 1)
    rw [hz]; dsimp only [euclidUnit] at ht; nlinarith

/-- A trimmed word has a live top bit unless it is empty; a numerical
bit certificate can therefore be used directly to bound tape length. -/
def Compact (a : Word) : Prop := a=[] ∨ 2^(a.length-1)≤value a

theorem compact_trim (a : Word) : Compact (trim a).1 := by
  by_cases z : (trim a).1=[]
  · exact Or.inl z
  exact Or.inr ((trim_high a z).trans (trim_val a).1.symm.le)

theorem Compact.width {a : Word} (h : Compact a) {w : ℕ} (b : value a<2^w) : a.length≤w := by
  rcases h with rfl | h
  · simp
  by_contra! hh
  have p := Nat.pow_le_pow_right (show 1≤2 by decide) (show w≤a.length-1 by omega)
  omega

#print axioms common_value
#print axioms common_limits
#print axioms Compact.width
end KiwiLean.R412.BitWork

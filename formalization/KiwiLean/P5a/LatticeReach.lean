import KiwiLean.P5a.DualOneHit
import Mathlib.GroupTheory.Archimedean

/-! A lattice supported on both sides of zero admits a possibly larger
span with positive-probability words for both unit shifts. No recurrence
or aperiodicity of the fixed-time walk is needed. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup Set
noncomputable section

inductive Reach (S : Set ℝ) : ℝ → Prop
  | zero : Reach S 0
  | step {x y : ℝ} (hx : x ∈ S) (hy : Reach S y) : Reach S (x+y)

variable {S : Set ℝ} {a b d : ℝ}

theorem atom (ha : a ∈ S) : Reach S a := by
  simpa only [add_zero] using Reach.step ha Reach.zero

theorem Reach.plus (ha : Reach S a) (hb : Reach S b) : Reach S (a+b) := by
  induction ha with
  | zero => simpa only [zero_add] using hb
  | step hx _ ih => rw [add_assoc]; exact Reach.step hx ih

theorem Reach.times (ha : Reach S a) (n : ℕ) : Reach S ((n:ℝ)*a) := by
  induction n with
  | zero => simpa using (Reach.zero (S := S))
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul]; exact ih.plus ha

theorem Reach.lattice (hS : ∀ x ∈ S, x ∈ zmultiples d) (ha : Reach S a) :
    a ∈ zmultiples d := by
  induction ha with
  | zero => exact (zmultiples d).zero_mem
  | step hx _ ih => exact (zmultiples d).add_mem (hS _ hx) ih

theorem nat_multiple (hd : 0 < d) (ha : 0 < a) (hx : a ∈ zmultiples d) :
    ∃ n : ℕ, 0 < n ∧ a = (n:ℝ)*d := by
  obtain ⟨k,rfl⟩ := mem_zmultiples_iff.mp hx
  rw [zsmul_eq_mul] at ha ⊢
  have hk : 0 < k := by exact_mod_cast pos_of_mul_pos_left ha hd.le
  lift k to ℕ using hk.le
  exact ⟨k,by exact_mod_cast hk,by simp⟩

theorem axis_gap (hd : 0 < d) (ha : 0 < a) (hx : a ∈ zmultiples d) : d ≤ a := by
  obtain ⟨n,hn,rfl⟩ := nat_multiple hd ha hx
  exact le_mul_of_one_le_left hd.le (by exact_mod_cast hn)

theorem Reach.reverse (ha : Reach S a) (hb : Reach S b)
    (hd : 0 < d) (hp : 0 < a) (hn : b < 0)
    (hx : a ∈ zmultiples d) (hy : b ∈ zmultiples d) :
    Reach S (-a) ∧ Reach S (-b) := by
  obtain ⟨n,hn',he⟩ := nat_multiple hd hp hx
  obtain ⟨m,hm',hf⟩ := nat_multiple hd (neg_pos.mpr hn) ((zmultiples d).neg_mem hy)
  have he' : b = -((m:ℝ)*d) := by linarith
  constructor
  · convert (ha.times (m-1)).plus (hb.times n) using 1
    rw [Nat.cast_sub hm',Nat.cast_one,he,he']
    ring
  · convert (ha.times m).plus (hb.times (n-1)) using 1
    rw [Nat.cast_sub hn',Nat.cast_one,he,he']
    ring

/-- Only use sums which can also be undone by forward words. -/
def reversible (S : Set ℝ) : AddSubgroup ℝ where
  carrier := {x | Reach S x ∧ Reach S (-x)}
  zero_mem' := ⟨.zero,by rw [neg_zero]; exact .zero⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨hx.1.plus hy.1,by rw [neg_add]; exact hx.2.plus hy.2⟩
  neg_mem' := by
    intro x hx
    exact ⟨hx.2,by rw [neg_neg]; exact hx.1⟩

theorem common_span (hd : 0 < d) (hS : ∀ x ∈ S, x ∈ zmultiples d)
    (hp : ∃ a ∈ S, 0 < a) (hn : ∃ b ∈ S, b < 0) :
    ∃ h : ℝ, 0 < h ∧ Reach S h ∧ Reach S (-h) ∧ ∀ x ∈ S, x ∈ zmultiples h := by
  obtain ⟨p,hp,hp'⟩ := hp
  obtain ⟨q,hq,hq'⟩ := hn
  have hin (x : ℝ) (hx : x ∈ S) : x ∈ reversible S := by
    refine ⟨atom hx,?_⟩
    rcases lt_trichotomy x 0 with h|h|h
    · exact ((atom hp).reverse (atom hx) hd hp' h (hS _ hp) (hS _ hx)).2
    · rw [h,neg_zero]; exact .zero
    · exact ((atom hx).reverse (atom hq) hd h hq' (hS _ hx) (hS _ hq)).1
  have hbot : reversible S ≠ ⊥ := by
    intro e
    have hh := hin p hp
    rw [e,AddSubgroup.mem_bot] at hh
    exact hp'.ne' hh
  have dis : Disjoint (reversible S : Set ℝ) (Ioo 0 d) := by
    refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
    exact not_lt.mpr (axis_gap hd hx'.1 (Reach.lattice hS hx.1)) hx'.2
  obtain ⟨h,hh⟩ := AddSubgroup.exists_isLeast_pos hbot hd dis
  have he := AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hh
  exact ⟨h,hh.1.2,hh.1.1.1,hh.1.1.2,fun x hx ↦ he.symm ▸ hin x hx⟩

#print axioms common_span
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit

import KiwiLean.P25b.ForwardSplit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! R408 §7. Reading transfers across skipped nodes. Count levels
strictly below k since the last elastic edge of level below k.
This convention includes the least priority without a separate case. -/
namespace KiwiLean.P25b.Decode
open Forward
set_option autoImplicit false

structure Tag (N D : ℕ) where
  level : Fin N
  head : Bool
  depth : Fin D
  count : Fin N → Fin D

variable {N D : ℕ} {M : Type*} [Monoid M]

instance : Finite (Tag N D) :=
  Finite.of_injective (fun t => (t.level,t.head,t.depth,t.count))
    (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp)

def Tag.priority (x : Tag N D) : ℕ := if x.head then x.level.val else N + x.depth.val

theorem Tag.bound (x : Tag N D) : x.priority < N + D := by
  unfold priority
  split <;> omega

/-- Only the counter at a threshold above an elastic head may reset. -/
structure Edge (x y : Tag N D) : Prop where
  depth : N ≤ y.priority → y.depth.val = x.depth.val+1
  count : ∀ k : Fin N, k.val ≤ y.priority →
    (y.count k).val = (x.count k).val + if y.level < k then 1 else 0

def Along (t : ℕ → Tag N D) (s e : ℕ) :=
  ∀ i, s ≤ i → i < e → Edge (t i) (t (i+1))

def Skip (t : ℕ → Tag N D) (s e : ℕ) :=
  ∀ i, s < i → i ≤ e → (t e).priority ≤ (t i).priority

variable {t : ℕ → Tag N D} {s e : ℕ}

/-- A rigid edge must land on an actual edge. -/
theorem adjacent (a : Along t s e) (g : Skip t s e) (rigid : N ≤ (t e).priority)
    (depth : (t e).depth.val = (t s).depth.val + 1) (se : s < e) : e = s+1 := by
  have eq (i : ℕ) (si : s ≤ i) (ie : i ≤ e) :
      (t i).depth.val + s = (t s).depth.val + i := by
    induction i,si using Nat.le_induction with
    | base => rfl
    | succ i si ih =>
      rw [(a i si ie).depth (rigid.trans (g _ (by omega) ie))]
      have := ih (by omega)
      omega
  have := eq e se.le le_rfl
  omega

/-- Equal endpoint counts exclude all low levels from an elastic gap. -/
theorem no_low (a : Along t s e) (g : Skip t s e) (k : Fin N)
    (kp : k.val ≤ (t e).priority) (same : (t s).count k = (t e).count k) :
    ∀ i, s < i → i ≤ e → k ≤ (t i).level := by
  have inc (i) (si : s ≤ i) (ie : i < e) := (a i si ie).count k
    (kp.trans (g (i+1) (by omega) ie))
  have weak (i j) (si : s ≤ i) (ij : i ≤ j) (je : j ≤ e) :
      ((t i).count k).val ≤ ((t j).count k).val := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      rw [inc j (si.trans ij) je]
      exact (ih (by omega)).trans (Nat.le_add_right ..)
  rintro (_|i) si ie
  · omega
  by_contra! h
  have l := weak s i le_rfl (by omega) (by omega)
  have r := weak (i+1) e (by omega) ie le_rfl
  rw [inc i (by omega) ie,ite_eq_left h,← same] at r
  omega

/-- The rigid guard forces the product across the whole matched pair.
All coordinates, including arities larger than the source label set,
are read in the very same monoid. -/
theorem guarded (p : Path M) (se : s+1 < e)
    (a : Along t (s+1) e) (g : Skip t (s+1) e) (k : Fin N)
    (start : (t s).level = k) (guard : (t (s+1)).level = k) (last : (t e).level = k)
    (kp : k.val ≤ (t e).priority) (same : (t (s+1)).count k = (t e).count k)
    (absorb : Absorbs p (fun i => (t i).level.val) s e) :
    p.seg s e = p.seg s (s+1) := by
  have low (i : ℕ) (l : s ≤ i) (u : i ≤ e) : k.val ≤ (t i).level.val := by
    rcases l.eq_or_lt with rfl|lt
    · rw [start]
    rcases (show s+1 ≤ i from lt).eq_or_lt with rfl|lt'
    · rw [guard]
    exact no_low a g k kp same i lt' u
  rw [← p.add (Nat.le_succ s) se.le]
  exact absorb k.val s (s+1) (s+1) e low ⟨le_rfl,by omega,congrArg Fin.val start⟩
    ⟨by omega,se.le,congrArg Fin.val guard⟩ ⟨by omega,se.le,congrArg Fin.val guard⟩
    ⟨by omega,le_rfl,congrArg Fin.val last⟩ (Nat.lt_succ_self _) se

#print axioms adjacent
#print axioms guarded
end KiwiLean.P25b.Decode

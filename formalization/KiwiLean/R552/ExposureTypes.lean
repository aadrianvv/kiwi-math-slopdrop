import KiwiLean.R552.ReversedProduct

/-! # The finite type space of retained exposure patterns -/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Profile

def Label (q s : ℕ) :=
  {p : Fin (s+1) × (Fin q → Fin (2*s+1)) // (∑ i, (p.2 i).val) ≤ 2*p.1.val}

instance (q s : ℕ) : Fintype (Label q s) := by unfold Label; infer_instance

instance (q s : ℕ) : DecidableEq (Label q s) := Classical.decEq _

variable {q s d r : ℕ}

def Label.shape (a : Label q s) : Shape (Fin q) where
  shift := a.1.1.val
  gap i := (a.1.2 i).val
  free := 2*a.1.1.val - ∑ i, (a.1.2 i).val
  balance := Nat.sub_add_cancel a.2

lemma Label.shift (a : Label q s) : a.shape.shift ≤ s := Nat.le_of_lt_succ a.1.1.isLt

/-- One retained exposure. Here `r` simultaneously bounds individual
missing degrees and controls the total number of exposed endpoints. -/
structure Tile (q s d r : ℕ) where
  cell : Fin q → Cell
  shift : ℕ
  bounded : shift ≤ s
  balance : ∑ i, (cell i).gap ≤ 2*shift
  near : ∀ i, Near (cell i).graph r
  small : ∀ i, (cell i).size ≤ d
  large : ∀ i, d ≤ (cell i).size + 8*r
  dense : ∀ i, 3*r < (cell i).size

namespace Tile

def label (X : Tile q s d r) : Label q s :=
  ⟨(⟨X.shift,Nat.lt_succ_of_le X.bounded⟩,fun i => ⟨(X.cell i).gap,by
    have hh := single_le_sum (s := univ) (f := fun i => (X.cell i).gap)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := X.balance
    have := X.bounded
    omega⟩),X.balance⟩

lemma shape_shift (X : Tile q s d r) : X.label.shape.shift = X.shift := rfl
lemma shape_gap (X : Tile q s d r) (i : Fin q) : X.label.shape.gap i = (X.cell i).gap := rfl

variable {D R : ℕ → ℕ} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (T : ∀ n, I n → Tile q s (D n) (R n))

def states (a : Label q s) (n : ℕ) : Finset (Σ n, I n) :=
  (univ.filter fun i => (T n i).label = a).map (Function.Embedding.sigmaMk n)

def atState (p : Σ n, I n) : Tile q s (D p.1) (R p.1) := T p.1 p.2

lemma state_spec {a : Label q s} {n : ℕ} {p : Σ n, I n} (hp : p ∈ states T a n) :
    p.1 = n ∧ (atState T p).label = a := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  exact ⟨rfl,(mem_filter.mp hx).2⟩

theorem grouped (n b : ℕ) :
    (∑ a : Label q s, if a.shape.shift ≤ b then
      ∑ j ∈ piAntidiag univ (b-a.shape.shift),
        ∑ p ∈ states T a n, ∏ i, ((atState T p).cell i).count (j i) else 0) =
    ∑ x, contribution (T n x).cell (T n x).shift b := by
  rw [← sum_fiberwise univ (fun x => (T n x).label)
    (fun x => contribution (T n x).cell (T n x).shift b)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp_rw [states,sum_map]
  by_cases ha : a.shape.shift ≤ b
  · rw [ite_eq_left ha]
    refine sum_congr rfl fun x hx => ?_
    have he := (mem_filter.mp hx).2
    rw [← he,shape_shift] at ha ⊢
    rw [contribution,ite_eq_left ha]
    rfl
  · rw [ite_eq_right ha]
    symm
    refine sum_eq_zero fun x hx => ?_
    rw [← (mem_filter.mp hx).2,shape_shift] at ha
    rw [contribution,ite_eq_right ha]

#print axioms grouped
end Tile
end KiwiLean.R552.Profile

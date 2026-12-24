import KiwiLean.P5e.TileWords

/-! A deterministic dyadic address, choosing the right child on
midpoint ties, with the rightmost endpoint kept in the final child.
All geometric tests still use closed intervals. -/
namespace KiwiLean.P5e.Spatial.Tile
open Finset
open scoped Classical
noncomputable section

def side (I : Tile) (x : ℝ) : Bool := decide (I.mid ≤ x)
def branch (I : Tile) (x : ℝ) : ℕ → Tile
  | 0 => I
  | n+1 => (branch I x n).child ((branch I x n).side x)
def word (I : Tile) (x : ℝ) (n : ℕ) (i : Fin n) := (I.branch x i.val).side x

variable {I : Tile} {x : ℝ}

theorem side_covers (hx : I.covers x) : (I.child (I.side x)).covers x := by
  by_cases h : I.mid ≤ x
  · rw [side,decide_eq_true h,covers,upper_lo,upper_hi]
    exact ⟨h,hx.2⟩
  · rw [side,decide_eq_false h,covers,lower_lo,lower_hi]
    exact ⟨hx.1,(not_le.mp h).le⟩

theorem branch_covers (hx : I.covers x) (n : ℕ) : (I.branch x n).covers x := by
  induction n with
  | zero => exact hx
  | succ n ih => exact side_covers ih

theorem branch_shift (I : Tile) (x : ℝ) (n : ℕ) :
    I.branch x (n+1) = (I.child (I.side x)).branch x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [branch,ih]
    rfl

theorem word_tail (I : Tile) (x : ℝ) (n : ℕ) :
    (fun i : Fin n ↦ I.word x (n+1) i.succ) = (I.child (I.side x)).word x n := by
  funext i
  exact congrArg (fun J ↦ J.side x) (I.branch_shift x i.val)

theorem desc_word (I : Tile) (x : ℝ) (n : ℕ) :
    desc n (I.word x n) I = I.branch x n := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    rw [desc,word_tail,show I.word x (n+1) 0 = I.side x from rfl,ih,branch_shift]

theorem branch_len (I : Tile) (x : ℝ) (n : ℕ) :
    (I.branch x n).len = I.len / 2^n := by rw [← desc_word,desc_len]

theorem defects_word (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) (I : Tile) (x : ℝ) (n : ℕ) :
    defects S f δ n (I.word x n) I = ∑ j ∈ range n, mark S f δ (I.branch x j) := by
  induction n generalizing I with
  | zero => simp [defects]
  | succ n ih =>
    rw [defects,word_tail,show I.word x (n+1) 0 = I.side x from rfl,ih,
      sum_range_succ',add_comm]
    simp only [branch_shift,show I.branch x 0 = I from rfl]

theorem defects_card (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) (I : Tile) (x : ℝ) (n : ℕ) :
    defects S f δ n (I.word x n) I =
      ((range n).filter fun j ↦ (I.branch x j).Bad S f δ).card := by
  rw [defects_word]
  simp only [mark,sum_boole,Nat.cast_id]

#print axioms defects_card
end
end KiwiLean.P5e.Spatial.Tile
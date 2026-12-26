import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Basic

/-! Favourite sites for integer-valued increments. Time zero contributes
one visit to the origin. The strict comparison in `Ahead` simultaneously
controls all possible tie choices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

abbrev Path := ℕ → ℤ

def shift (w : Path) (m : ℕ) : Path := fun j => w (m+j)
def position (w : Path) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, w i
def visits (w : Path) (n : ℕ) (z : ℤ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), if position w i = z then 1 else 0
def Favourite (w : Path) (n : ℕ) (z : ℤ) : Prop :=
  ∀ y, visits w n y ≤ visits w n z
def Ahead (w : Path) (n : ℕ) (x : ℝ) (k : ℕ) : Prop :=
  ∃ z, ∀ y : ℤ, (y:ℝ) ≤ x → visits w n y + k < visits w n z

def Robust (b : ℕ → ℝ) : Set Path :=
  {w | ∀ k : ℕ, ∃ᶠ n in atTop, Ahead w n (b n+k) k}

lemma position_zero (w : Path) : position w 0 = 0 := by simp [position]
lemma position_add (w : Path) (m n : ℕ) :
    position w (m+n) = position w m + position (shift w m) n := by
  exact Finset.sum_range_add _ _ _

lemma visits_add (w : Path) (m n : ℕ) (z : ℤ) :
    visits w (m+n) z = (∑ i ∈ Finset.range m, if position w i = z then 1 else 0) +
      visits (shift w m) n (z-position w m) := by
  unfold visits
  rw [Nat.add_assoc,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [position_add,add_comm]
  simp only [eq_sub_iff_add_eq]

lemma visits_cut (w : Path) {m n : ℕ} (h : m ≤ n) (z : ℤ) :
    let v := visits (shift w m) (n-m) (z-position w m)
    v ≤ visits w n z ∧ visits w n z ≤ v+m := by
  have E := visits_add w m (n-m) z
  rw [Nat.add_sub_of_le h] at E
  have L : (∑ i ∈ Finset.range m, if position w i = z then 1 else 0 : ℕ) ≤ m := by
    exact (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => by split <;> norm_num)).trans
      (by simp)
  dsimp only
  omega

lemma finite_change {w v : Path} {m n : ℕ} (e : shift w m = shift v m) (h : m ≤ n)
    (z : ℤ) : visits w n z ≤ visits v n (z - position w m + position v m) + m := by
  have A := (visits_cut w h z).2
  have B := (visits_cut v h (z - position w m + position v m)).1
  rw [e] at A
  rw [add_sub_cancel_right] at B
  omega

lemma Ahead.all {w : Path} {n k : ℕ} {x : ℝ} (h : Ahead w n x k)
    {z : ℤ} (hz : Favourite w n z) : x < z := by
  obtain ⟨y,d⟩ := h
  by_contra! p
  have := d _ p
  have := hz y
  omega

lemma Ahead.mono {w : Path} {n k l : ℕ} {x y : ℝ} (h : Ahead w n x k)
    (p : y ≤ x) (q : l ≤ k) : Ahead w n y l := by
  obtain ⟨z,d⟩ := h
  exact ⟨z,fun i hi => (Nat.add_le_add_left q _).trans_lt (d i (hi.trans p))⟩

end KiwiLean.S0009

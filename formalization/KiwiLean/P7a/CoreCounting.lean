import KiwiLean.P7a.Basic

/-! Counting missing pairs across a cut and using the book bound to control them. -/
namespace KiwiLean.P7a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def degOn (v : V) (X : Finset V) : ℝ := (G.neighborFinset v ∩ X).card

def misses (X Y : Finset V) : ℝ := ∑ x ∈ X, ((Y.card : ℝ) - degOn G x Y)

lemma degOn_le_card (v : V) (X : Finset V) : degOn G v X ≤ X.card := by
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

lemma degOn_nonneg (v : V) (X : Finset V) : 0 ≤ degOn G v X := Nat.cast_nonneg _

lemma degOn_add_compl (v : V) (X : Finset V) :
    degOn G v X + degOn G v Xᶜ = deg G v := by
  unfold degOn deg
  rw [← sdiff_eq_inter_compl, ← Nat.cast_add, card_inter_add_card_sdiff,
    G.card_neighborFinset_eq_degree]

lemma degOn_eq_sum (v : V) (X : Finset V) :
    degOn G v X = ∑ x ∈ X, if G.Adj v x then (1 : ℝ) else 0 := by
  rw [sum_boole]
  unfold degOn
  congr 2
  ext x
  simp [and_comm]

lemma sum_degOn_comm (X Y : Finset V) :
    ∑ x ∈ X, degOn G x Y = ∑ y ∈ Y, degOn G y X := by
  simp_rw [degOn_eq_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm]

lemma misses_eq_sub (X Y : Finset V) :
    misses G X Y = X.card * (Y.card : ℝ) - ∑ x ∈ X, degOn G x Y := by
  rw [misses, sum_sub_distrib, sum_const, nsmul_eq_mul]

lemma misses_comm (X Y : Finset V) : misses G X Y = misses G Y X := by
  rw [misses_eq_sub, misses_eq_sub, sum_degOn_comm, mul_comm]

lemma misses_nonneg (X Y : Finset V) : 0 ≤ misses G X Y :=
  sum_nonneg fun x _ => sub_nonneg.mpr (degOn_le_card G x Y)

/-- Two neighborhoods inside a set can overlap by at most their global codegree. -/
lemma degOn_add_le (x y : V) (X : Finset V) :
    degOn G x X + degOn G y X ≤ X.card + codeg G x y := by
  unfold degOn codeg
  rw [← Nat.cast_add, ← Nat.cast_add, ← card_union_add_card_inter]
  exact Nat.cast_le.mpr (Nat.add_le_add (card_le_card (union_subset inter_subset_right
    inter_subset_right)) (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)))

/-- Each neighbor in X misses at least the excess of the Y-degree over the book bound. -/
lemma book_misses {b : ℝ} (hB : BookBound G b) (v : V) (X Y : Finset V) :
    degOn G v X * (degOn G v Y - b) ≤ misses G X Y := by
  calc
    _ = ∑ _x ∈ G.neighborFinset v ∩ X, (degOn G v Y - b) := by
      rw [sum_const, nsmul_eq_mul, degOn]
    _ ≤ ∑ x ∈ G.neighborFinset v ∩ X, ((Y.card : ℝ) - degOn G x Y) := by
      refine sum_le_sum fun x hx => ?_
      have hvx := (G.mem_neighborFinset v x).mp (mem_inter.mp hx).1
      linarith only [degOn_add_le G v x Y, hB v x hvx]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun x _ _ => sub_nonneg.mpr (degOn_le_card G x Y)

end
end KiwiLean.P7a

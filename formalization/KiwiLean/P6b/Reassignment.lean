import KiwiLean.P6b.NondegreeParts

/-! P6b §3: moving vertices into their distinguished classes. The
number moved is at most the edit radius. The new partition retains
small edit cost, and its maximum missing cross degree is controlled. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

def moved (c d : V → I) := univ.filter (fun y ↦ c y ≠ d y)

@[simp] theorem mem_moved {c d : V → I} {y : V} :
    y ∈ moved c d ↔ c y ≠ d y := by
  simp [moved]

variable [DecidableEq V]

/-- Every vertex changing its class was anomalous in the old partition. -/
theorem moved_card_le (G : SimpleGraph V) (c d : V → I)
    (hsmall : ∀ u, (neighborsFor G c u (d u)).card + editRadius G c <
      (colorPart c (d u)).card) :
    (moved c d).card ≤ editRadius G c := by
  refine le_trans (card_le_card ?_) (trim_crossBad G c)
  intro u hu
  have hs : colorPart c (d u) ⊆ neighborsFor G c u (d u) ∪ crossMiss G c u := by
    intro y hy
    have he : c y = d u := (mem_filter.mp hy).2
    by_cases h : G.Adj u y
    · exact mem_union_left _ (mem_neighborsFor.mpr ⟨he,h⟩)
    · exact mem_union_right _ (mem_crossMiss.mpr ⟨(by rw [he]; exact mem_moved.mp hu),h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  exact mem_crossBad.mpr (Nat.lt_of_add_lt_add_left ((hsmall u).trans_le hc))

theorem relabel_part_card_le (c d : V → I) (i : I) :
    (colorPart d i).card ≤ (colorPart c i).card + (moved c d).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  by_cases hh : c y = d y
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh.trans (mem_filter.mp hy).2⟩)
  · exact mem_union_right _ (mem_moved.mpr hh)

theorem relabel_partMass (c d : V → I) (i : I) :
    |partMass c i - partMass d i| ≤ ((moved c d).card:ℝ) / Fintype.card V := by
  have h₁ := relabel_part_card_le c d i
  have h₂ := relabel_part_card_le d c i
  have he : moved d c = moved c d := by ext y; rw [mem_moved,mem_moved,ne_comm]
  rw [he] at h₂
  have hl : ((colorPart c i).card:ℝ) ≤ (colorPart d i).card + (moved c d).card := by
    exact_mod_cast h₂
  have hr : ((colorPart d i).card:ℝ) ≤ (colorPart c i).card + (moved c d).card := by
    exact_mod_cast h₁
  change |((colorPart c i).card:ℝ) / Fintype.card V -
      ((colorPart d i).card:ℝ) / Fintype.card V| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hr], by linarith only [hl]⟩)
    (Nat.cast_nonneg _)

theorem relabel_crossMiss (G : SimpleGraph V) (c d : V → I) (u : V) :
    (crossMiss G d u).card ≤ (outsideMiss G c u (d u)).card + (moved c d).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  by_cases hh : c y = d y
  · exact mem_union_left _ (mem_outsideMiss.mpr (by rw [hh]; exact mem_crossMiss.mp hy))
  · exact mem_union_right _ (mem_moved.mpr hh)

theorem relabel_mismatch (G : SimpleGraph V) (c d : V → I) :
    mismatch G.Adj (fun x y ↦ d x ≠ d y) ≤ mismatch G.Adj (fun x y ↦ c x ≠ c y) +
      2 * (moved c d).card * Fintype.card V := by
  let A := differences G.Adj (fun x y ↦ c x ≠ c y)
  let B := moved c d ×ˢ (univ : Finset V)
  let C := (univ : Finset V) ×ˢ moved c d
  have hs : differences G.Adj (fun x y ↦ d x ≠ d y) ⊆ A ∪ (B ∪ C) := by
    rintro ⟨x,y⟩ hxy
    by_cases hx : c x = d x
    · by_cases hy : c y = d y
      · exact mem_union_left _ (mem_differences.mpr (by rw [hx,hy]; exact mem_differences.mp hxy))
      · exact mem_union_right _ (mem_union_right _
          (mem_product.mpr ⟨mem_univ _,mem_moved.mpr hy⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_moved.mpr hx,mem_univ _⟩))
  have h := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le B C) _))
  simp only [B,C,card_product,card_univ] at h
  exact h.trans_eq (by unfold mismatch; dsimp only [A]; ring)

theorem reassign_bounds (G : SimpleGraph V) (c d : V → I) (K : ℕ)
    (hsmall : ∀ u, (neighborsFor G c u (d u)).card + (outsideMiss G c u (d u)).card ≤ K)
    (hwide : ∀ i, K + editRadius G c < (colorPart c i).card) :
    (moved c d).card ≤ editRadius G c ∧
    (∀ i, |partMass c i - partMass d i| ≤ (editRadius G c:ℝ) / Fintype.card V) ∧
    (∀ u, (crossMiss G d u).card ≤ K + editRadius G c) ∧
    mismatch G.Adj (fun x y ↦ d x ≠ d y) ≤ mismatch G.Adj (fun x y ↦ c x ≠ c y) +
      2 * editRadius G c * Fintype.card V := by
  have hm := moved_card_le G c d (fun u ↦
    (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (hsmall u)) _).trans_lt (hwide (d u)))
  refine ⟨hm,fun i ↦ (relabel_partMass c d i).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)),?_,?_⟩
  · intro u
    exact (relabel_crossMiss G c d u).trans
      (Nat.add_le_add ((Nat.le_add_left _ _).trans (hsmall u)) hm)
  · exact (relabel_mismatch G c d).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)) _)

/-- Common neighbors of a pair in a different part. -/
def pairNeighbors (G : SimpleGraph V) (c : V → I) (u v : V) (i : I) :=
  (neighborsFor G c u i).filter (fun y ↦ G.Adj v y)

theorem pair_neighbors_lower (G : SimpleGraph V) (c : V → I) (u v : V) (i : I)
    (hu : c u ≠ i) (hv : c v ≠ i) :
    (colorPart c i).card ≤ (pairNeighbors G c u v i).card +
      (crossMiss G c u).card + (crossMiss G c v).card := by
  have hs : colorPart c i ⊆ (pairNeighbors G c u v i ∪ crossMiss G c u) ∪ crossMiss G c v := by
    intro y hy
    have he : c y = i := (mem_filter.mp hy).2
    by_cases h : G.Adj v y
    · by_cases h' : G.Adj u y
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_neighborsFor.mpr ⟨he,h'⟩,h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_crossMiss.mpr
          ⟨(by rw [he]; exact hu),h'⟩))
    · exact mem_union_right _ (mem_crossMiss.mpr ⟨(by rw [he]; exact hv),h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

#print axioms reassign_bounds
#print axioms pair_neighbors_lower
end
end KiwiLean.P6b

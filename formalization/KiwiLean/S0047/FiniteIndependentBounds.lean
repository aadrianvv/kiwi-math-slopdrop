import KiwiLean.S0047.FiniteIndependentRows
import KiwiLean.S0047.FiniteCornerUpper

/-! A deletion that is horizontal both before and after transpose
removes a set of independent corners. This also bounds the full
contribution to the two-letter test, allowing for indicators. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram
noncomputable section
open scoped Classical

variable {α β : YoungDiagram}

lemma independent_end (ha : α.transpose = α) (H : α.InterlacedBy β)
    (T : α.InterlacedBy β.transpose) (z : ℕ × ℕ) (hz : z ∈ α.cells \ β.cells) :
    z.1 ∈ rowDrops α.rowLens ∧ rowEnd α z.1 = z := by
  obtain ⟨i,j⟩ := z
  obtain ⟨hit,miss⟩ := mem_sdiff.mp hz
  change (i,j) ∈ α at hit
  change (i,j) ∉ β at miss
  have B := mem_iff_lt_rowLen.mp hit
  have L := mt mem_iff_lt_rowLen.mpr miss
  have J := (interlacedBy_iff.mp H i).1
  have K := (interlacedBy_iff.mp T j).1
  rw [rowLen_transpose,←ha,rowLen_transpose] at K
  have U : ¬ j+1 < α.rowLen i := by
    intro h
    have A := mem_iff_lt_colLen.mp (show (i,j+1) ∈ α from mem_iff_lt_rowLen.mpr h)
    exact miss (mem_iff_lt_colLen.mpr (A.trans_le K))
  refine ⟨mem_drops.mpr (show α.rowLen (i+1) < α.rowLen i by omega),?_⟩
  exact Prod.ext rfl (show α.rowLen i-1 = j by omega)

def independentSet (α : YoungDiagram) (n : ℕ) :=
  univ.filter (fun b : Nat.Partition n =>
    α.InterlacedBy (partitionDiagram b) ∧ α.InterlacedBy (partitionDiagram b).transpose)

theorem independent_bound {n r : ℕ} (size : α.card = n+r) (ha : α.transpose = α) :
    (independentSet α n).card ≤ (rowDrops α.rowLens).card.choose r := by
  let L := independentSet α n
  let D (b : Nat.Partition n) := α.cells \ (partitionDiagram b).cells
  let f (b : Nat.Partition n) := (D b).image Prod.fst
  have sub (b : Nat.Partition n) (hb : b ∈ L) : (partitionDiagram b).cells ⊆ α.cells := by
    have H := (mem_filter.mp hb).2.1
    rw [interlacedBy_iff,←geometric_interlace] at H
    exact H.1
  have point (b : Nat.Partition n) (hb : b ∈ L) (z : ℕ × ℕ) (hz : z ∈ D b) :
      z.1 ∈ rowDrops α.rowLens ∧ rowEnd α z.1 = z :=
    independent_end ha (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2 z hz
  have recov (b : Nat.Partition n) (hb : b ∈ L) :
      (partitionDiagram b).cells = α.cells \ (f b).image (rowEnd α) := by
    have E : (f b).image (rowEnd α) = D b := by
      unfold f
      rw [image_image]
      exact image_congr (fun z hz => (point b hb z hz).2) |>.trans image_id
    rw [E]
    exact (Finset.sdiff_sdiff_eq_self (sub b hb)).symm
  rw [←card_powersetCard]
  apply card_le_card_of_injOn f
  · intro b hb
    apply mem_powersetCard.mpr
    constructor
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact (point b hb z hz).1
    have inj : Set.InjOn Prod.fst (↑(D b) : Set (ℕ × ℕ)) := by
      intro x hx y hy eq
      exact (point b hb x hx).2.symm.trans ((congrArg (rowEnd α) eq).trans (point b hb y hy).2)
    unfold f
    rw [card_image_of_injOn inj]
    unfold D
    rw [card_sdiff_of_subset (sub b hb)]
    change α.card - (partitionDiagram b).card = _
    rw [size,show (partitionDiagram b).card = n from card_ofPartition b]
    omega
  intro b hb c hc eq
  apply partitionDiagram_injective
  apply YoungGraph.diagram_ext_cells
  rw [recov b hb,recov c hc,eq]

theorem pair_test_upper {n : ℕ} (a : Tableau (n+2) α) (ha : α.transpose = α) (p : Bool) :
    (pairTest false (splitClass a p).val).re ≤ 2*((rowDrops α.rowLens).card.choose 2:ℝ) := by
  have size : α.card = n+2 := by simpa using (Fintype.card_congr a).symm
  let S := independentSet α n
  rw [pair_formula a ha,Complex.re_sum]
  have E : (∑ b : Nat.Partition n, (pairTerm α false p b).re) =
      ∑ b ∈ S, (pairTerm α false p b).re := by
    symm
    apply sum_subset (subset_univ S)
    intro b _ miss
    by_cases H : α.InterlacedBy (partitionDiagram b)
    · have T : ¬ α.InterlacedBy (partitionDiagram b).transpose :=
        fun e => miss (mem_filter.mpr ⟨mem_univ _,H,e⟩)
      have A : (partitionDiagram b).transpose ≠ partitionDiagram b := fun e => T (e.symm ▸ H)
      rw [pairTerm,ite_eq_left H,ite_eq_right T,indicator_vanish _ A]; simp
    rw [pairTerm,ite_eq_right H]; simp
  rw [E]
  calc
    _ ≤ ∑ _b ∈ S, (2:ℝ) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨H,T⟩ := (mem_filter.mp hb).2
      rw [pairTerm,ite_eq_left H,ite_eq_left T]
      exact contribution_le p b
    _ = 2 * (S.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      have K : (S.card:ℝ) ≤ (rowDrops α.rowLens).card.choose 2 := by exact_mod_cast independent_bound size ha
      linarith

#print axioms pair_test_upper
end
end KiwiLean.S0047.CriticalHook

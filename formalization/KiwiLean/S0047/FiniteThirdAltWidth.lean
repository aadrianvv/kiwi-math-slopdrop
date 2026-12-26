import KiwiLean.S0047.FiniteThirdAltPieri
import KiwiLean.S0047.FiniteThirdAltFloor
import KiwiLean.S0047.FiniteHorizontalBounds
import KiwiLean.S0047.FinitePairWidth
import KiwiLean.S0047.FiniteThirdGeometry

/-! Going from two to three letters adds just one new two-column
target. Its multiplicity is positive for both signs. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram Shape
noncomputable section
open scoped Classical

variable {n : ℕ}

lemma flat_base (hn : 0 < n) :
    (partitionDiagram (flatPartition hn)).rowLen 0 = n := by
  rw [flatPartition,partition_transpose,rowLen_transpose,column_height,Nat.sub_zero]

lemma flat_step (hn : 0 < n) {μ : YoungDiagram}
    (pieri : μ.transpose.InterlacedBy (partitionDiagram (flatPartition hn))) :
    (μ.rowLen 0 ≤ 2 ∧ μ.colLen 0 = n) ∨
    μ.transpose.InterlacedBy (partitionDiagram (flatPartition (show 0 < n+1 by omega))) := by
  rw [interlacedBy_iff] at pieri
  have H := (pieri 0).2
  rw [flat_base,rowLen_transpose] at H
  by_cases eq : μ.colLen 0 = n
  · left
    refine ⟨?_,eq⟩
    by_contra! h
    have B := mem_iff_lt_colLen.mp (show (0,2) ∈ μ from mem_iff_lt_rowLen.mpr h)
    have U := (pieri 1).1
    rw [rowLen_transpose,rowLen_zero_of_height_le _ (flat_height hn).le] at U
    exact (not_lt.mpr U) B
  right
  rw [interlacedBy_iff]
  intro i
  have J := pieri i
  by_cases Z : i = 0
  · subst i
    rw [flat_base,rowLen_transpose] at J ⊢
    rw [rowLen_transpose] at J ⊢
    omega
  have R (k : ℕ) (h : 0 < k) : (partitionDiagram (flatPartition h)).rowLen i = 0 :=
    rowLen_zero_of_height_le _ (by rw [flat_height];omega)
  rw [R] at J ⊢
  exact J

lemma diagonal_cut {α : YoungDiagram} (a : Tableau (n+3) α) (s : Bool)
    (hn : 0 < n) (r : Nat.Partition (n+3))
    (w : (partitionDiagram r).rowLen 0 ≤ 2) (h : (partitionDiagram r).colLen 0 = n)
    (miss : signedMultiplicity a (partitionTableau r) s = 0) :
    (diagonalTest (splitClass a s).val).re ≤
      (pairTest (n:=n+1) true (splitClass a s).val).re := by
  rw [diagonal_coefficients hn,pair_all_coefficients (show 0 < n+1 by omega),Complex.re_sum,Complex.re_sum]
  apply sum_le_sum
  intro q _
  by_cases J : (partitionDiagram q).transpose.InterlacedBy
      (partitionDiagram (flatPartition (show 0 < n+1 by omega)))
  · rw [ite_eq_left J]
    split <;> simp
  rw [ite_eq_right J]
  split
  · rename_i P
    obtain ⟨W,H⟩ := (flat_step hn P).resolve_right J
    have E : q = r := partitionDiagram_injective (thin_eq W w
      ((card_ofPartition q).trans (card_ofPartition r).symm) (H.trans h.symm))
    subst q
    simp [miss]
  exact le_rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem finite_triple_alt_count {i : Fin 55} (h : 13 ≤ i.val) :
    ((rowDrops (finiteSource i).rowLens).sym 2).card <
      3*(rowTriples (finiteSource i).rowLens).card := by
  have table : ∀ j : Fin 55, 13 ≤ j.val →
      ((rowDrops (finiteSourceRows j)).sym 2).card <
      3*(rowTriples (finiteSourceRows j)).card := by decide +kernel
  have pos : ∀ j : Fin 55, ∀ x ∈ finiteSourceRows j, 0 < x := by decide
  have E : (finiteSource i).rowLens = finiteSourceRows i :=
    rowLens_ofRowLens_eq_self (pos i)
  rw [E]
  exact table i h

lemma third_width_positive (p : Nat.Partition (n+3))
    (ha : (partitionDiagram p).transpose = partitionDiagram p) (hn : 0 < n) (s : Bool)
    (count : ((rowDrops (partitionDiagram p).rowLens).sym 2).card <
      3*(rowTriples (partitionDiagram p).rowLens).card)
    (r : Nat.Partition (n+3)) (w : (partitionDiagram r).rowLen 0 ≤ 2)
    (h : (partitionDiagram r).colLen 0 = n) :
    0 < signedMultiplicity (partitionTableau p) (partitionTableau r) s := by
  by_contra! miss
  obtain ⟨S,sz,good⟩ := third_family p ha
  have H := diagonal_floor p ha s S good
  rw [sz] at H
  have B := pair_diagonal_upper (n:=n+1) (partitionTableau p) ha s
  have K := diagonal_cut (partitionTableau p) s hn r w h (by omega)
  exact (not_le_of_gt count) (by exact_mod_cast (H.trans (K.trans B)))

theorem finite_third_width {i : Fin 55} (h : 13 ≤ i.val) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (w : μ.rowLen 0 ≤ 2)
    (height : μ.colLen 0 = i.val+7) : Both (finiteSource i) μ := by
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  let r := μ.toPartition size
  have R : partitionDiagram r = μ := ofPartition_toPartition size
  let p := (finiteSource i).toPartition (finiteSource_card i)
  have P : partitionDiagram p = finiteSource i := ofPartition_toPartition _
  rw [←R,←P]
  intro s
  apply Occurs.from_one (partitionTableau p) (partitionTableau r)
  exact third_width_positive (n:=i.val+7) p (by rw [P];exact finiteSource_self_conjugate i)
    (by omega) s (by rw [P];exact finite_triple_alt_count h) r (by rwa [R]) (by rwa [R])

#print axioms finite_third_width
end
end KiwiLean.S0047.CriticalHook

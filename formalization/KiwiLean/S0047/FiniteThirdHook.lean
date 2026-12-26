import KiwiLean.S0047.FiniteThirdGeometry
import KiwiLean.S0047.FiniteIndependentBounds
import KiwiLean.S0047.FinitePairHook

/-! The three-letter test strictly exceeds the two-letter test
for every remaining source. Pieri's rule gives both signs on the
third conjugate hook. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram Shape
noncomputable section

lemma third_hook_pieri {n : ℕ} {α : YoungDiagram} (a : Tableau (n+3) α)
    (hn : 3 < n+3) (p : Bool) :
    weightedBlock hn.le (splitClass a p).val =
      (signedMultiplicity a (partitionTableau (conjugateHook _ 3 hn)) p : ℂ) +
      (signedMultiplicity a (partitionTableau (conjugateHook _ 2 (by omega))) p : ℂ) := by
  rw [class_pieri (exact_hook_irrep hn)]
  simp only [pieriDual,show (3:ℕ) ≠ 0 by decide,ite_false,LinearMap.add_apply,hookCoeff,split_coeff]

lemma third_hook_positive {n : ℕ} (p : Nat.Partition (n+3))
    (ha : (partitionDiagram p).transpose = partitionDiagram p) (hn : 3 < n+3) (s : Bool)
    (count : 2*(rowDrops (partitionDiagram p).rowLens).card.choose 2 <
      3*(rowTriples (partitionDiagram p).rowLens).card) :
    0 < signedMultiplicity (partitionTableau p) (partitionTableau (conjugateHook _ 3 hn)) s := by
  obtain ⟨S,sz,good⟩ := third_family p ha
  have H := third_floor p s ha S good
  rw [third_hook_pieri _ hn,sz] at H
  norm_num at H
  have B := pair_test_upper (n:=n+1) (partitionTableau p) ha s
  rw [pair_hook_pieri _ (by omega)] at B
  norm_num at B
  have K : 2*((rowDrops (partitionDiagram p).rowLens).card.choose 2:ℝ) <
      3*((rowTriples (partitionDiagram p).rowLens).card:ℝ) := by exact_mod_cast count
  have L := lt_of_le_of_lt B (K.trans_le H)
  have V : (0:ℝ) < signedMultiplicity (partitionTableau p) (partitionTableau (conjugateHook _ 3 hn)) s := by
    linarith [Nat.cast_nonneg (α:=ℝ) (signedMultiplicity (partitionTableau p)
      (partitionTableau (conjugateHook _ 1 (by omega))) s)]
  exact_mod_cast V

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem finite_triple_count {i : Fin 55} (h : 13 ≤ i.val) :
    2*(rowDrops (finiteSource i).rowLens).card.choose 2 <
      3*(rowTriples (finiteSource i).rowLens).card := by
  have table : ∀ j : Fin 55, 13 ≤ j.val →
      2*(rowDrops (finiteSourceRows j)).card.choose 2 <
      3*(rowTriples (finiteSourceRows j)).card := by decide +kernel
  have pos : ∀ j : Fin 55, ∀ x ∈ finiteSourceRows j, 0 < x := by decide
  have E : (finiteSource i).rowLens = finiteSourceRows i :=
    rowLens_ofRowLens_eq_self (pos i)
  rw [E]
  exact table i h

theorem finite_third_hook {i : Fin 55} (h : 13 ≤ i.val) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (wide : 4 ≤ μ.rowLen 0)
    (tall : i.val+7 ≤ μ.colLen 0) : Both (finiteSource i) μ := by
  let n := i.val+7
  have hn : 3 < n+3 := by unfold n;omega
  let q := conjugateHook (n+3) 3 hn
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have E : partitionDiagram q = μ := by
    apply YoungGraph.diagram_ext_cells
    apply Finset.eq_of_subset_of_card_le
    · rintro ⟨a,b⟩ hb
      change (a,b) ∈ YoungDiagram.ofPartition (conjugateHook (n+3) 3 hn) at hb
      change (a,b) ∈ μ
      rw [mem_iff_lt_rowLen,hook_row] at hb
      split_ifs at hb with ha lt
      · subst a
        exact mem_iff_lt_rowLen.mpr (by omega)
      · have : b = 0 := by omega
        subst b
        apply mem_iff_lt_colLen.mpr
        unfold n at lt
        omega
      omega
    change μ.card ≤ (YoungDiagram.ofPartition q).card
    rw [size,card_ofPartition]
  let p := (finiteSource i).toPartition (finiteSource_card i)
  have P : partitionDiagram p = finiteSource i := ofPartition_toPartition _
  rw [←E,←P]
  intro s
  apply Occurs.from_one (partitionTableau p) (partitionTableau q)
  exact third_hook_positive (n:=n) p (by rw [P];exact finiteSource_self_conjugate i) hn s
    (by rw [P];exact finite_triple_count h)

#print axioms finite_third_hook
end
end KiwiLean.S0047.CriticalHook

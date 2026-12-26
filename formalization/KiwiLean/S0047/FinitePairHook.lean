import KiwiLean.S0047.FinitePairGeometry
import KiwiLean.S0047.FiniteCornerUpper

/-! The two-box strip lower bound exceeds the entire one-box
stabilizer contribution at the prescribed finite sources. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram Shape
noncomputable section
open scoped Classical

lemma pair_hook_pieri {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (hn : 2 < n+2) (p : Bool) :
    pairTest false (splitClass a p).val =
      (signedMultiplicity a (partitionTableau (conjugateHook _ 2 hn)) p : ℂ) +
      (signedMultiplicity a (partitionTableau (conjugateHook _ 1 (by omega))) p : ℂ) := by
  have E : pairTest false (splitClass a p).val =
      weightedBlock hn.le (splitClass a p).val := by
    unfold pairTest
    simp only [lineWeight,Bool.false_eq_true,ite_false,mul_one]
    rfl
  rw [E,class_pieri (exact_hook_irrep hn)]
  simp only [pieriDual,show (2:ℕ) ≠ 0 by decide,ite_false,LinearMap.add_apply,hookCoeff,split_coeff]

lemma pair_hook_positive {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (hn : 2 < n+2) (p : Bool)
    (S : Finset (Nat.Partition n)) (count : α.colLen 0 < S.card)
    (good : ∀ b ∈ S, GoodPair α b) :
    0 < signedMultiplicity a (partitionTableau (conjugateHook _ 2 hn)) p := by
  have H := pair_floor a ha false p S good
  rw [pair_hook_pieri a hn p] at H
  norm_num at H
  have L : S.card ≤ signedMultiplicity a (partitionTableau (conjugateHook _ 2 hn)) p +
      signedMultiplicity a (partitionTableau (conjugateHook _ 1 (by omega))) p := by exact_mod_cast H
  have B := point_upper (n:=n+1) a ha (by omega) p
  change signedMultiplicity a (partitionTableau (conjugateHook (n+2) 1 (by omega))) p +
    signedMultiplicity a (partitionTableau (conjugateHook (n+2) 0 (by omega))) p ≤ α.colLen 0 at B
  omega

theorem finite_pair_hook {i : Fin 55} (h : 12 ≤ i.val) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (wide : 3 ≤ μ.rowLen 0)
    (tall : i.val+8 ≤ μ.colLen 0) : Both (finiteSource i) μ := by
  let n := i.val+8
  have hn : 2 < n+2 := by unfold n;omega
  let q := conjugateHook (n+2) 2 hn
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have E : partitionDiagram q = μ := by
    apply YoungGraph.diagram_ext_cells
    apply Finset.eq_of_subset_of_card_le
    · rintro ⟨a,b⟩ hb
      change (a,b) ∈ YoungDiagram.ofPartition (conjugateHook (n+2) 2 hn) at hb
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
  rw [←E]
  obtain ⟨S,count,good⟩ := finite_pair_family h
  let a := canonicalTableau _ (finiteSource_card i)
  intro p
  apply Occurs.from_one a (partitionTableau q)
  exact pair_hook_positive (n:=n) a (finiteSource_self_conjugate i) hn p S count good

#print axioms finite_pair_hook
end
end KiwiLean.S0047.CriticalHook

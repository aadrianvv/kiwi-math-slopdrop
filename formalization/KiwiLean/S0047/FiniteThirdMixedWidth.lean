import KiwiLean.S0047.FiniteThirdMixedCut
import KiwiLean.S0047.FiniteThirdMixedFloor
import KiwiLean.S0047.FiniteThirdHook

/-! The mixed shape also occurs on both sides of the split. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram Shape
noncomputable section

lemma third_mixed_positive {n : ℕ} (p : Nat.Partition (n+3))
    (ha : (partitionDiagram p).transpose = partitionDiagram p) (hn : 0 < n) (s : Bool)
    (count : 2*(rowDrops (partitionDiagram p).rowLens).card.choose 2 <
      3*(rowTriples (partitionDiagram p).rowLens).card)
    (count' : ((rowDrops (partitionDiagram p).rowLens).sym 2).card <
      3*(rowTriples (partitionDiagram p).rowLens).card)
    (r : Nat.Partition (n+3)) (w : (partitionDiagram r).rowLen 0 = 3)
    (h : (partitionDiagram r).colLen 0 = n) :
    0 < signedMultiplicity (partitionTableau p) (partitionTableau r) s := by
  by_contra! miss
  obtain ⟨S,sz,good⟩ := third_family p ha
  have H := mixed_floor p s ha S good
  rw [sz] at H
  have B := pair_diagonal_upper (n:=n+1) (partitionTableau p) ha s
  have A := pair_test_upper (n:=n+1) (partitionTableau p) ha s
  have K := mixed_cut (partitionTableau p) s hn r w h (by omega)
  have L : 6*(rowTriples (partitionDiagram p).rowLens).card ≤
      2*(rowDrops (partitionDiagram p).rowLens).card.choose 2 +
      ((rowDrops (partitionDiagram p).rowLens).sym 2).card := by
    exact_mod_cast (H.trans (K.trans (add_le_add A B)))
  omega

theorem finite_third_mixed {i : Fin 55} (h : 13 ≤ i.val) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (w : μ.rowLen 0 = 3)
    (height : μ.colLen 0 = i.val+7) : Both (finiteSource i) μ := by
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  let r := μ.toPartition size
  have R : partitionDiagram r = μ := ofPartition_toPartition size
  let p := (finiteSource i).toPartition (finiteSource_card i)
  have P : partitionDiagram p = finiteSource i := ofPartition_toPartition _
  rw [←R,←P]
  intro s
  apply Occurs.from_one (partitionTableau p) (partitionTableau r)
  exact third_mixed_positive (n:=i.val+7) p (by rw [P];exact finiteSource_self_conjugate i)
    (by omega) s (by rw [P];exact finite_triple_count h)
    (by rw [P];exact finite_triple_alt_count h) r (by rwa [R]) (by rwa [R])

#print axioms finite_third_mixed
end
end KiwiLean.S0047.CriticalHook

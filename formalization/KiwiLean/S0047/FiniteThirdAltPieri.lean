import KiwiLean.S0047.FiniteThirdDiagonal
import KiwiLean.S0047.FinitePairPieri

/-! The two-sided sign test counts all constituents whose transposes
are horizontal extensions of the flat partition. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl OAI.Saxl.Columns Finset YoungDiagram Shape
noncomputable section
open scoped Classical

lemma diagonal_character {n : ℕ} (hn : 0 < n) (q : Nat.Partition (n+3)) :
    diagonalTest (spechtCharacter q).val =
      if (partitionDiagram q).transpose.InterlacedBy (partitionDiagram (flatPartition hn))
        then (1:ℂ) else 0 := by
  let t := partitionTableau q.conjugate
  have E := third_coeff q.conjugate (flatPartition hn)
  rw [←partition_transpose]
  apply Eq.trans _ E
  have V (g : PermN n) (b : PermN 3) :
      (spechtCharacter q).val (thirdBlock n (g,b))*signC g*signC b =
      (spechtRep t).character (thirdBlock n (g,b)) := by
    have H := turned_character q (thirdBlock n (g,b))
    rw [show signC (thirdBlock n (g,b)) = signC g * signC b from
        sign_block (N:=n+3) (r:=3) (by omega) (g,b),←mul_assoc] at H
    exact H.trans (specht_inv t _).symm
  change chiAvg (fun u : PermN n × PermN 3 =>
      (spechtCharacter q).val (thirdBlock n u) * signC u.1 * signC u.2) =
    chiAvg (fun g : PermN n =>
      (thirdMean (spechtCharacter q.conjugate)).val g *
        (spechtRep (partitionTableau (flatPartition hn))).character g⁻¹)
  unfold chiAvg
  rw [Nat.card_prod,show Nat.card (PermN 3) = 6 by rw [Nat.card_perm,Nat.card_fin];decide,
    Nat.cast_mul,Nat.cast_ofNat,mul_inv,Fintype.sum_prod_type]
  rw [mul_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  dsimp only
  rw [trivial_row_value _ (flat_height hn),mul_one]
  change (6:ℂ)⁻¹ * (∑ b, (spechtCharacter q).val (thirdBlock n (g,b))*signC g*signC b) =
    (6:ℂ)⁻¹ * (∑ b, (spechtRep t).character (thirdBlock n (g,b)))
  simp_rw [V]

lemma diagonal_coefficients {n : ℕ} (hn : 0 < n) {α : YoungDiagram}
    (a : Tableau (n+3) α) (p : Bool) :
    diagonalTest (splitClass a p).val =
      ∑ q : Nat.Partition (n+3), if
        (partitionDiagram q).transpose.InterlacedBy (partitionDiagram (flatPartition hn))
        then (signedMultiplicity a (partitionTableau q) p : ℂ) else 0 := by
  let m (q : Nat.Partition (n+3)) := (signedMultiplicity a (partitionTableau q) p : ℂ)
  have ex (g : PermN (n+3)) :
      (splitClass a p).val g = ∑ q : Nat.Partition (n+3), m q * (spechtCharacter q).val g := by
    simpa only [m,split_coeff] using expand_class (splitClass a p) g
  let J (q : Nat.Partition (n+3)) (u : PermN n × PermN 3) :=
    (spechtCharacter q).val (thirdBlock n u) * signC u.1 * signC u.2
  calc
    _ = chiAvg (fun u => ∑ q : Nat.Partition (n+3), m q * J q u) := by
      apply congrArg chiAvg
      funext u
      rw [ex,sum_mul,sum_mul]
      apply sum_congr rfl
      intro q _
      unfold J
      ring
    _ = _ := by
      rw [avg_sum (fun q u => m q * J q u)]
      apply sum_congr rfl
      intro q _
      rw [avg_scale]
      change m q * diagonalTest (spechtCharacter q).val = _
      rw [diagonal_character hn]
      split <;> simp [m]

#print axioms diagonal_coefficients
end
end KiwiLean.S0047.CriticalHook

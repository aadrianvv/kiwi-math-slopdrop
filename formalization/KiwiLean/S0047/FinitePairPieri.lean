import KiwiLean.S0047.FinitePairHook
import KiwiLean.S0047.FiniteStripPrefix

/-! The sign test on both blocks is the ordinary horizontal Pieri
test on the transposed target. Its only possible terms have at most
two columns and height at least the size of the first block. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl OAI.Saxl.Columns Finset YoungDiagram Shape
noncomputable section
open scoped Classical

def flatPartition {n : ℕ} (h : 0 < n) := (conjugateHook n 0 h).conjugate

lemma column_height {n r : ℕ} (h : r < n) :
    (partitionDiagram (conjugateHook n r h)).colLen 0 = n-r := by
  change (YoungDiagram.ofPartition _).colLen 0 = _
  rw [←length_rowLens,hook_rows,List.length_cons,List.length_replicate]
  omega

lemma column_width {n r : ℕ} (h : r < n) :
    (partitionDiagram (conjugateHook n r h)).rowLen 0 = r+1 := by
  change (YoungDiagram.ofPartition _).rowLen 0 = _
  rw [hook_row]
  simp

lemma flat_height {n : ℕ} (h : 0 < n) :
    (partitionDiagram (flatPartition h)).colLen 0 = 1 := by
  rw [flatPartition,partition_transpose,colLen_transpose,column_width]

lemma pair_character {n : ℕ} (hn : 0 < n) (q : Nat.Partition (n+2)) :
    pairTest true (spechtCharacter q).val =
      if (partitionDiagram q).transpose.InterlacedBy (partitionDiagram (flatPartition hn))
        then (1:ℂ) else 0 := by
  let t := partitionTableau q.conjugate
  have E := mean_coeff t (flatPartition hn)
  rw [←partition_transpose]
  apply Eq.trans _ E
  have V (g : PermN n) (b : PermN 2) :
      (spechtCharacter q).val (pairBlock n (g,b))*signC g*signC b =
      (spechtRep t).character (pairBlock n (g,b)) := by
    have H := turned_character q (pairBlock n (g,b))
    rw [show signC (pairBlock n (g,b)) = signC g * signC b from
        sign_block (N:=n+2) (r:=2) (by omega) (g,b),←mul_assoc] at H
    exact H.trans (specht_inv t _).symm
  rw [pair_test_sum]
  change chiAvg _ = chiAvg (fun g : PermN n =>
    (meanClass t).val g * (spechtRep (partitionTableau (flatPartition hn))).character g⁻¹)
  apply congrArg chiAvg
  funext g
  rw [trivial_row_value _ (flat_height hn),mul_one]
  change _ = (2:ℂ)⁻¹*((spechtRep t).character (pairBlock n (g,1)) +
    (spechtRep t).character (pairBlock n (g,pairSwap)))
  rw [←V,←V,show signC (1:PermN 2) = 1 by simp,show lineWeight true pairSwap = signC pairSwap from rfl]
  ring

lemma pair_all_coefficients {n : ℕ} (hn : 0 < n) {α : YoungDiagram}
    (a : Tableau (n+2) α) (p : Bool) :
    pairTest true (splitClass a p).val =
      ∑ q : Nat.Partition (n+2), if
        (partitionDiagram q).transpose.InterlacedBy (partitionDiagram (flatPartition hn))
        then (signedMultiplicity a (partitionTableau q) p : ℂ) else 0 := by
  let m (q : Nat.Partition (n+2)) := (signedMultiplicity a (partitionTableau q) p : ℂ)
  have ex (g : PermN (n+2)) :
      (splitClass a p).val g = ∑ q : Nat.Partition (n+2), m q * (spechtCharacter q).val g := by
    simpa only [m,split_coeff] using expand_class (splitClass a p) g
  let J (q : Nat.Partition (n+2)) (u : PermN n × PermN 2) :=
    (spechtCharacter q).val (pairBlock n u) * signC u.1 * lineWeight true u.2
  calc
    _ = chiAvg (fun u => ∑ q : Nat.Partition (n+2), m q * J q u) := by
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
      change m q * pairTest true (spechtCharacter q).val = _
      rw [pair_character hn]
      split <;> simp [m]

#print axioms pair_all_coefficients
end
end KiwiLean.S0047.CriticalHook

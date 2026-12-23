import KiwiLean.S0047.EnlargedStaircase
import KiwiLean.S0047.ParityIndex
import KiwiLean.S0047.RankedReduction

/-! Every degree in the infinite branch has exactly the manuscript's specified
self-conjugate source, with correct cardinality and sign parity. Only the two positive
nonexceptional ranks remain to certify at that source. -/
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section

def largeDiagram (n : ℕ) (hn : 65 ≤ n) : YoungDiagram :=
  enlarged (parityIndex n) (armRadius n/2) (1+armRadius n%2)
    (by have := parityIndex_ge_ten hn; omega) (by omega)

theorem largeDiagram_card (n : ℕ) (hn : 65 ≤ n) : (largeDiagram n hn).card = n := by
  have hD := index_decomposition hn
  change n = (parityIndex n)*(parityIndex n+1)/2+2*armRadius n at hD
  unfold largeDiagram
  rw [enlarged_card,staircase_card]; omega

theorem largeDiagram_self (n : ℕ) (hn : 65 ≤ n) : (largeDiagram n hn).transpose = largeDiagram n hn :=
  enlarged_self_transpose _ _ _ _ _

theorem largeDiagram_durfee (n : ℕ) (hn : 65 ≤ n) : durfee (largeDiagram n hn) = (parityIndex n+1)/2 :=
  enlarged_durfee _ _ _ _ _

theorem largeDiagram_cols (n : ℕ) (hn : 65 ≤ n) (j : ℕ) :
    (largeDiagram n hn).colLen j = enlargedHeight (parityIndex n) (armRadius n/2) (1+armRadius n%2) j :=
  enlarged_colLen _ _ _ _ _ _

def largeTableau (n : ℕ) (hn : 65 ≤ n) : Tableau n (largeDiagram n hn) :=
  canonicalTableau _ (largeDiagram_card n hn)

theorem large_sign_parity (n : ℕ) (hn : 65 ≤ n) {μ : YoungDiagram} (t : Tableau n μ) (hc : μ.rowLen 0=1) :
    let p : Bool := decide (Even ((n-(parityIndex n+1)/2)/2))
    signedMultiplicity (largeTableau n hn) t p = 1 ∧ signedMultiplicity (largeTableau n hn) t (!p) = 0 := by
  have H := self_conjugate_sign_location (largeDiagram_self n hn) (largeTableau n hn) t hc
  simpa only [signFlip,largeDiagram_card,largeDiagram_durfee] using H

theorem large_witness_reduction (n : ℕ) (hn : 65 ≤ n) : OptimalSplitSource (largeTableau n hn) ↔
    ∀ (μ : YoungDiagram) (t : Tableau n μ), ExteriorRequired μ →
      0 < signedMultiplicity (largeTableau n hn) t true ∧ 0 < signedMultiplicity (largeTableau n hn) t false :=
  optimal_iff_double_required (by omega) _ (largeDiagram_self n hn)

#print axioms largeDiagram_card
#print axioms large_sign_parity
#print axioms large_witness_reduction
end
end KiwiLean.S0047

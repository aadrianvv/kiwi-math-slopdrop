import KiwiLean.P6b.ExactPartitionChains
import KiwiLean.P6b.ExactWitness

/-! Missing-only lower classification directly on a coloring of the
incomparability graph. The comparison order is supplied at the same
size and the same number of comparable pairs. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a
noncomputable section

variable {V I : Type} [Fintype I] {d : ℕ}

def SmallBudget (m : I → ℕ) (d : ℕ) :=
  ∀ a, 16*d ≤ m a ∧ 258*d*(Fintype.card I)^2 < m a

theorem small_budget {m : I → ℕ} (hd : 1 ≤ d) {α : ℝ} {n : ℕ}
    (hm : ∀ a, α*n ≤ (m a:ℝ))
    (hδ : (d:ℝ) ≤ α/(17+258*(Fintype.card I:ℝ)^2)*n) :
    SmallBudget m d := by
  intro a
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hδ
  have hh : d*(17+258*(Fintype.card I)^2) ≤ m a := by
    exact_mod_cast hδ.trans (hm a)
  rw [show d*(17+258*(Fintype.card I)^2) = 17*d+258*d*(Fintype.card I)^2 by ring] at hh
  omega

variable [DecidableEq I] [Fintype V] [DecidableEq V] [PartialOrder V] [Nonempty V]

theorem missing_minimum_of_partition (c : V → I) (hI : 2 ≤ Fintype.card I)
    (hi : internalCount (compGraph V)ᶜ c = 0)
    (hD : missingCount (compGraph V)ᶜ c = d) (hd : 1 ≤ d)
    (hsmall : SmallBudget (chainSizes c) d) :
    ∃ (e : Blocks (chainSizes c) ≃ V) (a b : I) (l : ℕ),
      ChainBoxes e ∧ (∀ z, c (e z) = z.1) ∧ (crossPairs e).card = d ∧
      a ≠ b ∧ chainSizes c b ≤ chainSizes c a ∧
      LeastPair (chainSizes c) (chainSizes c a) (chainSizes c b) ∧
      Realizes (Fintype.card V) (comparisons V) l ∧
      (l:ℝ) = lowerValue V (chainSizes c) (chainSizes c a) (chainSizes c b) d ∧
      l ≤ extensions V ∧
      (extensions V = l ↔ BestDemand (chainSizes c) (demands e) (chainSizes c a) (chainSizes c b) d) := by
  obtain ⟨e,hc,hcolor⟩ := partition_chains c hi
  have he := (partition_budget c hi e hc).trans hD
  obtain ⟨a,b,hab,hs,hpair⟩ := least_pair_exists (chainSizes c) hI
  have ht : d ≤ chainSizes c b := (show d ≤ 16*d by omega).trans (hsmall b).1
  obtain ⟨k,l,hr,hk,hl⟩ := lower_attained e hab rfl rfl hd ht hs hpair (hsmall a).1 (hsmall a).2
  have hcount := chain_count e hc
  rw [he] at hcount
  have hke : k = comparisons V := by omega
  obtain ⟨hle,heq⟩ := exact_chain_minimum e hc he hd ht hs hpair (hsmall a).1 (hsmall a).2
  rw [← hl] at hle heq
  refine ⟨e,a,b,l,hc,hcolor,he,hab,hs,hpair,hke ▸ hr,hl,Nat.cast_le.mp hle,?_⟩
  exact Nat.cast_inj.symm.trans heq

#print axioms small_budget
#print axioms missing_minimum_of_partition
end
end KiwiLean.P6b.Exact

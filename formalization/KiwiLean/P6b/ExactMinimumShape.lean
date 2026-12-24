import KiwiLean.P6b.ExactPosetShape
import KiwiLean.P6b.ExactOrderEquality

/-! When there are no internal edges in the incomparability graph,
an actual minimum has either disjoint chains or the optimal rectangle
order on a least pair. This includes every reciprocal minimum. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Reciprocal Filter Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    [Fintype I] [DecidableEq I] {p α : ℝ} {K : ℕ}

theorem base_minimum {m : I → ℕ} (e : Blocks m ≃ V) (hc : ChainBoxes e)
    (he : (crossPairs e).card = 0) :
    extensions V * (∏ i, (m i).factorial) = (Fintype.card V).factorial := by
  have hd : demands e = ∅ := card_eq_zero.mp ((demands_card e).trans he)
  have hh := words_factorial (e.trans (Fintype.equivFin V))
  rw [Fintype.card_fin] at hh
  rw [extensions_by_demands e hc]
  simpa only [accepted,rejected,hd,biUnion_empty,sdiff_empty] using hh

def MinimumList (c : V → I) : Prop :=
  ∃ e : Blocks (chainSizes c) ≃ V, ChainBoxes e ∧ (∀ z, c (e z) = z.1) ∧
    (crossPairs e).card = missingCount (compGraph V)ᶜ c ∧
    (((crossPairs e).card = 0 ∧
      extensions V * (∏ i, (chainSizes c i).factorial) = (Fintype.card V).factorial) ∨
    ∃ (a b : I) (d : ℕ), (crossPairs e).card = d ∧ 1 ≤ d ∧ d ≤ chainSizes c b ∧
      a ≠ b ∧ chainSizes c b ≤ chainSizes c a ∧
      LeastPair (chainSizes c) (chainSizes c a) (chainSizes c b) ∧
      BestChainOrder e (chainSizes c a) (chainSizes c b) d ∧
      (extensions V:ℝ) = lowerValue V (chainSizes c) (chainSizes c a) (chainSizes c b) d)

def minimumTolerance (α : ℝ) (k : ℕ) := α/(17+258*(k:ℝ)^2)

theorem minimum_of_fits [Nonempty V] (hp : 0 ≤ p) (hI : 2 ≤ Fintype.card I)
    (hcount : comparisons V = (Fintype.card V).choose 2 - targetEdges p (Fintype.card V))
    (hopt : extensions V ≤ fMinus (Fintype.card V) p)
    {c : V → I} (hc : Fits p (compGraph V)ᶜ c α K (minimumTolerance α (Fintype.card I)))
    (hi : internalCount (compGraph V)ᶜ c = 0) : MinimumList c := by
  let d := missingCount (compGraph V)ᶜ c
  by_cases hd : d = 0
  · obtain ⟨e,he,hcol⟩ := partition_chains c hi
    have hh := partition_budget c hi e he
    have h₀ := hh.trans hd
    exact ⟨e,he,hcol,hh,.inl ⟨h₀,base_minimum e he h₀⟩⟩
  have hd' : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hsmall : SmallBudget (chainSizes c) d :=
    small_budget (n := Fintype.card V) (α := α) hd' hc.loc.1 hc.loc.2.2.1
  obtain ⟨e,a,b,l,he,hcol,hcross,hab,hs,hpair,hr,hval,hle,heq⟩ :=
    missing_minimum_of_partition c hI hi rfl hd' hsmall
  have hlo : (comparisons V:ℝ) ≤ p*((Fintype.card V).choose 2:ℝ) := by
    rw [hcount]
    exact complementary_le hp _
  have hl : fMinus (Fintype.card V) p ≤ l := by
    unfold fMinus
    exact Nat.sInf_le ⟨comparisons V,hr,hlo⟩
  have hel := (hopt.trans hl).antisymm hle
  have ht : d ≤ chainSizes c b := (show d ≤ 16*d by omega).trans (hsmall b).1
  exact ⟨e,he,hcol,hcross,.inr ⟨a,b,d,hcross,hd',ht,hab,hs,hpair,
    (best_iff_order e he hd' ht hpair).mp (heq.mp hel),by rw [hel,hval]⟩⟩

theorem reciprocal_minima {t : ℕ} (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
      Fintype.card W = n →
      comparisons W = n.choose 2 - targetEdges (pivot t) n →
      extensions W ≤ fMinus n (pivot t) →
      ∃ c : W → Fin (t+1),
        Fits (pivot t) (compGraph W)ᶜ c (pivot t/2) 0 (minimumTolerance (pivot t/2) (t+1)) ∧
        MinimumList c := by
  have hp := pivot_pos t
  have he : 0 < minimumTolerance (pivot t/2) (t+1) := by unfold minimumTolerance; positivity
  filter_upwards [reciprocal_posets ht _ he,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro W fw dw pw hw hc hv
  subst n
  let : Nonempty W := Fintype.card_pos_iff.mp hn'
  obtain ⟨c,hc'⟩ := (hn W rfl).2 hc hv
  have hI : 2 ≤ Fintype.card (Fin (t+1)) := by rw [Fintype.card_fin]; omega
  refine ⟨c,hc',minimum_of_fits (α := pivot t/2) (K := 0) hp.le hI hc hv ?_ (Nat.eq_zero_of_le_zero hc'.loc.2.1)⟩
  rw [Fintype.card_fin]
  exact hc'

#print axioms base_minimum
#print axioms minimum_of_fits
#print axioms reciprocal_minima
end
end KiwiLean.P6b.Exact

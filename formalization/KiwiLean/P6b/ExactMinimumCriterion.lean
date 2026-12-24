import KiwiLean.P6b.ExactMinimumValues

/-! A structural membership test for the zero-surplus or deficit
branch of the minimum list. No extension counts occur in the test. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Reciprocal Filter Finset
open scoped Classical
noncomputable section

def ChainRecipe (V : Type) [Fintype V] [PartialOrder V] (k : ℕ) (p x : ℝ) : Prop :=
  ∃ (m : Fin k → ℕ) (e : Blocks m ≃ V),
    (∀ i, 0 < m i) ∧ (∑ i, m i) = Fintype.card V ∧ ChainBoxes e ∧
    ((crossCount m = targetEdges p (Fintype.card V) ∧ (crossPairs e).card = 0 ∧
      x = chainBase m (Fintype.card V)) ∨
    ∃ (a b : Fin k) (d : ℕ), a ≠ b ∧ m b ≤ m a ∧ LeastPair m (m a) (m b) ∧
      1 ≤ d ∧ d ≤ m b ∧ crossCount m = targetEdges p (Fintype.card V) + d ∧
      BestChainOrder e (m a) (m b) d ∧
      x = chainBase m (Fintype.card V) * (1-violation (m a) (m b) d))

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    {k K : ℕ} {p x α ε : ℝ}

theorem ChainRecipe.correct (h : ChainRecipe V k p x) :
    comparisons V = (Fintype.card V).choose 2 - targetEdges p (Fintype.card V) ∧
    (extensions V:ℝ) = x ∧ x ∈ minimumValues k p (Fintype.card V) := by
  obtain ⟨m,e,hm,hs,hc,h⟩ := h
  rcases h with ⟨he,hz,rfl⟩ | ⟨a,b,d,hab,hs',hl,hd,ht,he,hb,rfl⟩
  · have hh := chain_count e hc
    rw [hz] at hh
    refine ⟨count_of_sizes (d := 0) hs he hh,?_,m,hm,hs,.inl ⟨he,rfl⟩⟩
    have hf : 0 < ∏ i, ((m i).factorial:ℝ) :=
      prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    unfold chainBase
    apply (eq_div_iff hf.ne').mpr
    exact_mod_cast base_minimum e hc hz
  · obtain ⟨hh,hv⟩ := best_chain_value e hc hd ht hs' hl hb
    exact ⟨count_of_sizes hs he hh,hv,m,hm,hs,.inr ⟨a,b,d,hab,hs',hl,hd,ht,he,rfl⟩⟩

theorem chain_recipe_of_fits {c : V → Fin k} (h : Fits p (compGraph V)ᶜ c α K ε)
    (hi : internalCount (compGraph V)ᶜ c = 0) (hlist : MinimumList c) :
    ChainRecipe V k p (extensions V:ℝ) := by
  have hb : crossCount (chainSizes c) = targetEdges p (Fintype.card V) +
      missingCount (compGraph V)ᶜ c := by
    have hh := cross_balance (compGraph V)ᶜ c
    rw [h.edges,hi,add_zero] at hh
    exact hh.symm
  obtain ⟨e,hc,_,he,hcase⟩ := hlist
  refine ⟨chainSizes c,e,fun i ↦ Nat.zero_lt_of_lt (h.roomy i),color_total c,hc,?_⟩
  rw [← he] at hb
  rcases hcase with ⟨h₀,hfac⟩|⟨a,b,d,hd,hd',ht,hab,hs',hl,ho,hval⟩
  · rw [h₀,add_zero] at hb
    refine Or.inl ⟨hb,h₀,?_⟩
    have hf : 0 < ∏ i, ((chainSizes c i).factorial:ℝ) :=
      prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    unfold chainBase
    apply (eq_div_iff hf.ne').mpr
    exact_mod_cast hfac
  · rw [hd] at hb
    exact Or.inr ⟨a,b,d,hab,hs',hl,hd',ht,hb,ho,hval⟩

theorem reciprocal_minimum_iff {t : ℕ} (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
      Fintype.card W = n →
      (((comparisons W:ℝ) ≤ pivot t*(n.choose 2:ℝ) ∧ extensions W = fMinus n (pivot t)) ↔
        ∃ x, ChainRecipe W (t+1) (pivot t) x ∧ IsLeast (minimumValues (t+1) (pivot t) n) x) := by
  filter_upwards [reciprocal_minimum_values ht,reciprocal_minima ht,
    eventually_gt_atTop (0:ℕ)] with n hv hm hn
  intro W fw dw pw hw
  subst n
  constructor
  · rintro ⟨hc,he⟩
    have hr : Realizes (Fintype.card W) (comparisons W) (extensions W) :=
      ⟨W,fw,dw,pw,rfl,rfl,rfl⟩
    have hcount := (minus_saturates (pivot_pos t).le (pivot_le_one t) hn hr hc he.le).1
    obtain ⟨c,h,hlist⟩ := hm W rfl hcount he.le
    exact ⟨_,chain_recipe_of_fits h (Nat.eq_zero_of_le_zero h.loc.2.1) hlist,by rwa [he]⟩
  · rintro ⟨x,h,hx⟩
    obtain ⟨hc,he,_⟩ := h.correct
    rw [hc]
    exact ⟨complementary_le (pivot_pos t).le _,Nat.cast_injective (he.trans (hx.unique hv))⟩

#print axioms ChainRecipe.correct
#print axioms chain_recipe_of_fits
#print axioms reciprocal_minimum_iff
end
end KiwiLean.P6b.Exact

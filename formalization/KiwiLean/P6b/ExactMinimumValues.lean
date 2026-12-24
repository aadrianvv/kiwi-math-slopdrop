import KiwiLean.P6b.ExactMinimumShape
import KiwiLean.P6b.ExactRectangleValue
import KiwiLean.P6b.ExactSaturation
import KiwiLean.P6a.Chains

/-! Compare the values for all positive size lists and all allowed
rectangle sizes, without a small-budget assumption on competitors.
At reciprocal density the fully joined surplus branch is unnecessary. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Reciprocal Filter Finset
open scoped Classical
noncomputable section

def chainBase {I : Type} [Fintype I] (m : I → ℕ) (n : ℕ) :=
  (n.factorial:ℝ)/(∏ i, ((m i).factorial:ℝ))

def minimumValues (k : ℕ) (p : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ m : Fin k → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i) = n ∧
    ((crossCount m = targetEdges p n ∧ x = chainBase m n) ∨
    ∃ (a b : Fin k) (d : ℕ), a ≠ b ∧ m b ≤ m a ∧ LeastPair m (m a) (m b) ∧
      1 ≤ d ∧ d ≤ m b ∧ crossCount m = targetEdges p n + d ∧
      x = chainBase m n * (1-violation (m a) (m b) d))}

variable {p : ℝ} {k n d C : ℕ}

theorem count_of_sizes {I : Type} [Fintype I] {m : I → ℕ}
    (hs : (∑ i, m i) = n) (he : crossCount m = targetEdges p n + d)
    (hc : 2*C+n = (∑ i, (m i)^2) + 2*d) : C = n.choose 2 - targetEdges p n := by
  have hh : n^2 = 2*n.choose 2 + n := by
    have he' : (n:ℝ)^2 = 2*(n.choose 2:ℝ) + n := by rw [Nat.cast_choose_two]; ring
    exact_mod_cast he'
  have hu : ∑ i, (m i)^2 ≤ n^2 := by
    rw [← hs]
    exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _
  rw [crossCount,hs] at he
  omega

theorem minimum_values_bound (hp : 0 ≤ p) {x : ℝ} (h : x ∈ minimumValues k p n) :
    (fMinus n p:ℝ) ≤ x := by
  obtain ⟨m,_,hs,h⟩ := h
  have hm {c l} (hr : Realizes n c l) (hc : c = n.choose 2 - targetEdges p n) :
      fMinus n p ≤ l := by
    exact Nat.sInf_le ⟨c,hr,by rw [hc]; exact complementary_le hp n⟩
  rcases h with ⟨he,rfl⟩ | ⟨a,b,d,hab,hs',hl,hd,ht,he,rfl⟩
  · obtain ⟨c,l,hr,hc,hle⟩ := disjoint_chains m hs.symm
    have he' := count_of_sizes (d := 0) hs he (C := c) hc
    have hf : 0 < ∏ i, ((m i).factorial:ℝ) := prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    apply (Nat.cast_le.mpr (hm hr he')).trans
    unfold chainBase
    apply (le_div_iff₀ hf).mpr
    exact_mod_cast hle
  · obtain ⟨c,l,hr,hc,hval⟩ := feasible_rectangle m hab hd ht hs' hl
    rw [hs] at hr hc hval
    rw [chainBase,← hval]
    exact Nat.cast_le.mpr (hm hr (count_of_sizes hs he hc))

theorem minimum_values_mem {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    {α ε : ℝ} {c : V → Fin k} (h : Fits p (compGraph V)ᶜ c α 0 ε) (hlist : MinimumList c) :
    (extensions V:ℝ) ∈ minimumValues k p (Fintype.card V) := by
  have hi := Nat.eq_zero_of_le_zero h.loc.2.1
  have hb : crossCount (chainSizes c) = targetEdges p (Fintype.card V) +
      missingCount (compGraph V)ᶜ c := by
    have hh := cross_balance (compGraph V)ᶜ c
    rw [h.edges,hi,add_zero] at hh
    exact hh.symm
  have hs (i) : 0 < chainSizes c i := Nat.zero_lt_of_lt (h.roomy i)
  refine ⟨chainSizes c,hs,color_total c,?_⟩
  obtain ⟨e,_,_,he,hcase⟩ := hlist
  rw [← he] at hb
  rcases hcase with ⟨h₀,hfac⟩|⟨a,b,d,hd,hd',ht,hab,hs',hl,_,hval⟩
  · rw [h₀,add_zero] at hb
    refine Or.inl ⟨hb,?_⟩
    have hf : 0 < ∏ i, ((chainSizes c i).factorial:ℝ) :=
      prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    unfold chainBase
    apply (eq_div_iff hf.ne').mpr
    exact_mod_cast hfac
  · rw [hd] at hb
    exact Or.inr ⟨a,b,d,hab,hs',hl,hd',ht,hb,hval⟩

theorem reciprocal_minimum_values {t : ℕ} (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, IsLeast (minimumValues (t+1) (pivot t) n) (fMinus n (pivot t):ℝ) := by
  filter_upwards [exact_attainment (pivot_pos t) (pivot_lt_one ht),reciprocal_minima ht]
    with n ha hm
  obtain ⟨V,_,_,_,hn,hc,he⟩ := ha.2
  obtain ⟨c,hc',hlist⟩ := hm V hn hc he.le
  have hh := minimum_values_mem hc' hlist
  rw [he,hn] at hh
  exact ⟨hh,fun _ h ↦ minimum_values_bound (pivot_pos t).le h⟩

#print axioms count_of_sizes
#print axioms minimum_values_bound
#print axioms reciprocal_minimum_values
end
end KiwiLean.P6b.Exact

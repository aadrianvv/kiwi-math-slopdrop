import KiwiLean.P6b.ExactParallelMinimum
import KiwiLean.P6b.ExactInternalFits

/-! The exact eventual minimum at every complementary density 0 < p ≤ 1/2.
Minimize the stated numerical list and keep every winning recipe.
The recipe test uses orders and sizes only, not extension counts. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Filter Finset
open scoped Classical
noncomputable section

variable {k n : ℕ} {p x : ℝ}

theorem minimum_scores_bound (hp : 0 ≤ p) (h : x ∈ minimumScores k p n) :
    (fMinus n p:ℝ) ≤ x := by
  rcases h with h|⟨m,i,r,hm,hn,_,hi,he,rfl⟩
  · exact minimum_values_bound hp h
  obtain ⟨l,hr,hl⟩ := internal_minimum_attained hm hn he hi
  rw [← hl]
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨_,hr,complementary_le hp _⟩)

theorem minimum_recipe_of_fits {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    [Nonempty V] {α : ℝ} {K : ℕ} {c : V → Fin k}
    (hp : 0 ≤ p) (hk : 2 ≤ k)
    (hc : comparisons V = (Fintype.card V).choose 2 - targetEdges p (Fintype.card V))
    (he : extensions V ≤ fMinus (Fintype.card V) p)
    (h : Fits p (compGraph V)ᶜ c α K (minimumTolerance α k)) :
    MinimumRecipe V k p (extensions V:ℝ) := by
  by_cases hi : internalCount (compGraph V)ᶜ c = 0
  · have hI : 2 ≤ Fintype.card (Fin k) := by rwa [Fintype.card_fin]
    have hlist := minimum_of_fits (α := α) (K := K) hp hI hc he
      (c := c) (by rwa [Fintype.card_fin]) hi
    exact .inl (chain_recipe_of_fits h hi hlist)
  have hd := (Nat.mul_eq_zero.mp h.loc.2.2.2).resolve_left hi
  obtain ⟨ho,⟨i,hi'⟩,hv⟩ := internal_minimum_of_fits hp he h hd
  have hb := cross_balance (compGraph V)ᶜ c
  rw [h.edges,hd,add_zero] at hb
  exact .inr ⟨c,i,_,fun a ↦ Nat.zero_lt_of_lt (h.roomy a),hd,rfl,Nat.pos_of_ne_zero hi,
    hi',hb.symm,ho,hv⟩

theorem minimum_theorem (hp : 0 < p) (hp' : p ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop,
      IsLeast (minimumScores ⌈1/p⌉₊ p n) (fMinus n p:ℝ) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V], Fintype.card V = n →
        (((comparisons V:ℝ) ≤ p*(n.choose 2:ℝ) ∧ extensions V = fMinus n p) ↔
          ∃ x, MinimumRecipe V ⌈1/p⌉₊ p x ∧ IsLeast (minimumScores ⌈1/p⌉₊ p n) x) := by
  have hu : p < 1 := by linarith only [hp']
  have hk : 2 ≤ ⌈1/p⌉₊ := by
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by
      rw [Nat.cast_one,lt_div_iff₀ hp,one_mul]
      exact hu))
  obtain ⟨α,ha,K,hloc⟩ := poset_localizes hp hp'
  have he : 0 < minimumTolerance α ⌈1/p⌉₊ := by unfold minimumTolerance; positivity
  filter_upwards [hloc _ he,exact_attainment hp hu,eventually_gt_atTop (0:ℕ)]
    with n hs hat hn
  have necessity (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W]
      (hw : Fintype.card W = n) (hc : comparisons W = n.choose 2 - targetEdges p n)
      (hv : extensions W = fMinus n p) : MinimumRecipe W ⌈1/p⌉₊ p (extensions W:ℝ) := by
    subst n
    let : Nonempty W := Fintype.card_pos_iff.mp hn
    obtain ⟨c,hc'⟩ := (hs W rfl).2 hc hv.le
    exact minimum_recipe_of_fits hp.le hk hc hv.le hc'
  have hleast : IsLeast (minimumScores ⌈1/p⌉₊ p n) (fMinus n p:ℝ) := by
    obtain ⟨W,_,_,_,hw,hc,hv⟩ := hat.2
    let : Nonempty W := Fintype.card_pos_iff.mp (hw.symm ▸ hn)
    have hh := (necessity W hw hc hv).correct.2.2
    rw [hv,hw] at hh
    exact ⟨hh,fun _ h ↦ minimum_scores_bound hp.le h⟩
  refine ⟨hleast,?_⟩
  intro V fv dv pv hv
  let : Nonempty V := Fintype.card_pos_iff.mp (hv.symm ▸ hn)
  constructor
  · rintro ⟨hc,he⟩
    have hr : Realizes n (comparisons V) (extensions V) := ⟨V,fv,dv,pv,hv,rfl,rfl⟩
    have hcount := (minus_saturates hp.le hu.le hn hr hc he.le).1
    exact ⟨_,necessity V hv hcount he,by rwa [he]⟩
  · rintro ⟨x,h,hx⟩
    obtain ⟨hc,he,_⟩ := h.correct
    rw [hv] at hc
    rw [hc]
    exact ⟨complementary_le hp.le _,Nat.cast_injective (he.trans (hx.unique hleast))⟩

#print axioms minimum_scores_bound
#print axioms minimum_recipe_of_fits
#print axioms minimum_theorem
end
end KiwiLean.P6b.Exact

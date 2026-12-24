import KiwiLean.P6b.ExactLists

/-! Equivalent fixed-count formulation. The comparison here is only
against orders with exactly the same prescribed number of pairs. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Filter

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    {p : ℝ} {n : ℕ}

private theorem upper_equiv (hn : Fintype.card V = n)
    (hat : Realizes n (targetEdges p n) (fPlus n (1-p))) :
    (comparisons V = targetEdges p n ∧
      ∀ l, Realizes n (targetEdges p n) l → l ≤ extensions V) ↔
    ((1-p)*(n.choose 2:ℝ) ≤ comparisons V ∧ extensions V = fPlus n (1-p)) := by
  have hr : Realizes n (comparisons V) (extensions V) :=
    ⟨V,inferInstance,inferInstance,inferInstance,hn,rfl,rfl⟩
  have hb := targetEdges_lower p n
  constructor
  · rintro ⟨hc,he⟩
    have hh : (1-p)*(n.choose 2:ℝ) ≤ comparisons V := by rwa [hc]
    exact ⟨hh,(plus_saturates hr hh (he _ hat)).2⟩
  · rintro ⟨hc,he⟩
    refine ⟨(plus_saturates hr hc he.ge).1,?_⟩
    intro l hl
    rw [he]
    exact le_csSup (bounded_extensions n (1-p)) ⟨_,hl,hb⟩

private theorem lower_equiv (hn : Fintype.card V = n) (hn' : 0 < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hat : Realizes n (n.choose 2 - targetEdges p n) (fMinus n p)) :
    (comparisons V = n.choose 2 - targetEdges p n ∧
      ∀ l, Realizes n (n.choose 2 - targetEdges p n) l → extensions V ≤ l) ↔
    ((comparisons V:ℝ) ≤ p*(n.choose 2:ℝ) ∧ extensions V = fMinus n p) := by
  have hr : Realizes n (comparisons V) (extensions V) :=
    ⟨V,inferInstance,inferInstance,inferInstance,hn,rfl,rfl⟩
  have hb := complementary_le hp n
  constructor
  · rintro ⟨hc,he⟩
    have hh : (comparisons V:ℝ) ≤ p*(n.choose 2:ℝ) := by rwa [hc]
    exact ⟨hh,(minus_saturates hp hp' hn' hr hh (he _ hat)).2⟩
  · rintro ⟨hc,he⟩
    refine ⟨(minus_saturates hp hp' hn' hr hc he.le).1,?_⟩
    intro l hl
    rw [he]
    exact Nat.sInf_le ⟨_,hl,hb⟩

theorem exact_levels (hp : 0 < p) (hp' : p ≤ 1/2) :
    let k := ⌈1/p⌉₊
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
      Fintype.card W = n →
      ((comparisons W = targetEdges p n ∧
        ∀ l, Realizes n (targetEdges p n) l → l ≤ extensions W) ↔
          ∃ x, MaximumRecipe (V := W) k p x ∧ IsGreatest (Prod.fst '' sortedScores k p n) x) ∧
      ((comparisons W = n.choose 2 - targetEdges p n ∧
        ∀ l, Realizes n (n.choose 2 - targetEdges p n) l → extensions W ≤ l) ↔
          ∃ y, MinimumRecipe W k p y ∧ IsLeast (Prod.snd '' sortedScores k p n) y) := by
  have hu : p < 1 := by linarith only [hp']
  filter_upwards [exact_lists hp hp',exact_attainment hp hu,eventually_gt_atTop (0:ℕ)]
    with n hs hat hn
  intro W fw dw pw hw
  obtain ⟨hupp,hlow⟩ := hs.2.2.2.2.2 W hw
  exact ⟨(upper_equiv hw hat.1).trans hupp,(lower_equiv hw hn hp.le hu.le hat.2).trans hlow⟩

#print axioms exact_levels
end KiwiLean.P6b.Exact

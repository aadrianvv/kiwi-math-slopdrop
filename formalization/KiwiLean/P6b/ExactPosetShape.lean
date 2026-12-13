import KiwiLean.P6b.ExactLocalization
import KiwiLean.P6b.ExactCap

/-! Transfer localization to the two exact comparison levels.
All offsets are determined by the sizes, and the budget can be made
smaller than any fixed positive proportion of every part. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Reciprocal Filter
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I]

def sizes (c : V → I) (i : I) := (colorPart c i).card

structure Fits (p : ℝ) (G : SimpleGraph V) (c : V → I) (α : ℝ) (K : ℕ) (ε : ℝ) : Prop where
  loc : Localized G c α K ε
  edges : G.edgeFinset.card = targetEdges p (Fintype.card V)
  surplus : internalCount G c = targetEdges p (Fintype.card V) - crossCount (sizes c)
  deficit : missingCount G c = crossCount (sizes c) - targetEdges p (Fintype.card V)
  roomy : ∀ i, 4*(internalCount G c + missingCount G c) < sizes c i

variable {p α ε : ℝ} {k K : ℕ}

theorem fitting (G : SimpleGraph V) (c : V → I)
    (he : G.edgeFinset.card = targetEdges p (Fintype.card V))
    (hl : Localized G c α K (min ε (α/8)))
    (hn : 8*(K:ℝ) < α*Fintype.card V) : Fits p G c α K ε := by
  obtain ⟨hs,hD⟩ := cross_defects G c hl.2.2.2
  rw [he] at hs hD
  have hh := hl.2.2.1
  have hb (x : ℝ) (hx : min ε (α/8) ≤ x) : (missingCount G c:ℝ) ≤ x*Fintype.card V :=
    hh.trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
  refine ⟨⟨hl.1,hl.2.1,hb ε (min_le_left _ _),hl.2.2.2⟩,he,hs,hD,?_⟩
  intro i
  have hc : (internalCount G c:ℝ) ≤ K := Nat.cast_le.mpr hl.2.1
  have h₁ : 4*((internalCount G c:ℝ) + missingCount G c) < (sizes c i:ℝ) := by
    change _ < ((colorPart c i).card:ℝ)
    linarith only [hn,hc,hb _ (min_le_right _ _),hl.1 i]
  exact_mod_cast h₁

def PosetShapes (p : ℝ) (k : ℕ) (α : ℝ) (K : ℕ) :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
    Fintype.card W = n →
    (comparisons W = targetEdges p n → fPlus n (1-p) ≤ extensions W →
       ∃ c : W → Fin k, Fits p (compGraph W) c α K ε) ∧
    (comparisons W = n.choose 2 - targetEdges p n → extensions W ≤ fMinus n p →
       ∃ c : W → Fin k, Fits p (compGraph W)ᶜ c α K ε)

private theorem edge_card_eq {W : Type} {G : SimpleGraph W} {A B : Fintype G.edgeSet} :
    (@SimpleGraph.edgeFinset W G A).card = (@SimpleGraph.edgeFinset W G B).card := by
  rw [Subsingleton.elim A B]

theorem Stable.posets (hs : Stable p k α K) (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < α) :
    PosetShapes p k α K := by
  intro ε hε
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hs (min ε (α/8)) (lt_min hε (by positivity)),
    hn.eventually (eventually_gt_atTop (8*(K:ℝ)/α)),eventually_gt_atTop (0:ℕ)]
    with n hb hK hn₀
  intro W fw dw pw he
  subst n
  let : Nonempty W := Fintype.card_pos_iff.mp hn₀
  have hl : 8*(K:ℝ) < α*Fintype.card W := by
    rw [mul_comm α]
    exact (div_lt_iff₀ ha).mp hK
  constructor
  · intro hc hv
    have he' := (compare_edges W).trans hc
    obtain ⟨h₁,h₂⟩ := target_cap (compGraph W) hp' he'
    have h₃ : (fPlus (Fintype.card W) (1-p):ℝ)/(Fintype.card W).factorial ≤
        gridVolume (compGraph W) := by
      rw [volume_extensions]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (by positivity)
    obtain ⟨c,hc'⟩ := hb W (compGraph W) rfl h₁ h₂ (.inl h₃)
    exact ⟨c,fitting _ _ he' hc' hl⟩
  · intro hc hv
    have he' := complement_target W hp.le hc
    let : DecidableRel ((compGraph W)ᶜ).Adj :=
      @SimpleGraph.Compl.adjDecidable W (compGraph W)
        (fun a b ↦ Classical.propDecidable ((compGraph W).Adj a b))
        (fun a b ↦ Classical.propDecidable (a = b))
    obtain ⟨h₁,h₂⟩ := target_cap (compGraph W)ᶜ hp' he'
    have h₃ : 1 ≤ (fMinus (Fintype.card W) p:ℝ) * gridVolume (compGraph W)ᶜ := by
      have hh := volume_product (compGraph W)
      rw [volume_extensions,mul_div_cancel₀ _ (by positivity)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (gridVolume_nonneg _))
    obtain ⟨c,hc'⟩ := hb W (compGraph W)ᶜ rfl h₁ h₂ (.inr h₃)
    exact ⟨c,fitting _ _ (edge_card_eq.trans he') hc' hl⟩

theorem poset_localizes (hp : 0 < p) (hp' : p ≤ 1/2) :
    ∃ α > 0, ∃ K : ℕ, PosetShapes p ⌈1/p⌉₊ α K := by
  obtain ⟨α,ha,K,hs⟩ := localizes hp hp'
  exact ⟨α,ha,K,Stable.posets hs hp (by linarith only [hp']) ha⟩

theorem reciprocal_posets {t : ℕ} (ht : 1 ≤ t) :
    PosetShapes (pivot t) (t+1) (pivot t/2) 0 := by
  obtain ⟨_,h⟩ := Scalar.exists_profile
  exact (stable_reciprocal h ht).posets (pivot_pos t) (pivot_le_one t) (half_pos (pivot_pos t))

#print axioms poset_localizes
#print axioms reciprocal_posets
end
end KiwiLean.P6b.Exact

import KiwiLean.P6b.TwoPartPairFixed
import KiwiLean.P6b.TwoPartSlice
import KiwiLean.P6b.ProbeEdge

/-! Any violation of the half-cost comparison forces the residual
edges to run between the exceptional set and the core. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]
  {p t C δ ρ σ ξ : ℝ} {H : ℝ → ℝ} {V X : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}

set_option maxHeartbeats 850000 in
theorem clean_if_high (h : Near 1 H p true ρ σ G c) (P : Params 1 H p true C δ)
    (e : ∀ j, X j ⊕ A ≃ V j)
    (hg : ∀ j a, c j (returned (e j) a) = false)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      δ*Fintype.card (V j))
    (hoff : Tendsto (fun j ↦ offset p (Fintype.card (V j))
      (colorPart (c j) true).card) atTop (𝓝 t)) (hξ : 0 < ξ)
    (hhigh : ∀ᶠ j in atTop, C * (exponential p (Fintype.card A) t / 2) + ξ < rel 1 H p (G j)) :
    ∀ᶠ j in atTop,
      (∀ u v, c j (baseMap (e j) u) = c j (baseMap (e j) v) →
        ¬(G j).Adj (baseMap (e j) u) (baseMap (e j) v)) ∧
      (∀ a b, ¬(G j).Adj (returned (e j) a) (returned (e j) b)) := by
  apply Eventually.and
  · let B (j : ℕ) := (G j).comap (baseMap (e j))
    let f (j : ℕ) := c j ∘ baseMap (e j)
    by_contra! hbad
    obtain ⟨φ,hφ,hp⟩ := exists_seq_forall_of_frequently hbad
    have hk (j : ℕ) : 1 ≤ ((insideGraph (B (φ j)) (f (φ j))).induce
        (↑(univ : Finset (X (φ j))) : Set (X (φ j)))).edgeFinset.card := by
      rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset
        (G := insideGraph (B (φ j)) (f (φ j))),filter_true_of_mem (fun _ _ ↦ subset_univ _)]
      obtain ⟨x,y,hc',he⟩ := hp j
      exact card_pos.mpr ⟨Sym2.mk x y,SimpleGraph.mem_edgeFinset.mpr ⟨he,hc'⟩⟩
    have hn (j : ℕ) : 2*1 ≤ (univ : Finset (X (φ j))).card := by
      obtain ⟨x,y,_,he⟩ := hp j
      have hxy : x ≠ y := fun hh ↦ he.ne (congrArg (baseMap (e (φ j))) hh)
      have hh := card_le_card (subset_univ ({x,y} : Finset (X (φ j))))
      simpa only [card_pair hxy,mul_one] using hh
    obtain ⟨ψ,u,F,g,hψ,hK,_,hg',hF⟩ := fixed_edge_selection (V := fun j ↦ X (φ j))
      (fun j ↦ B (φ j)) (fun j ↦ f (φ j)) (fun _ ↦ univ) hk hn
    obtain ⟨x,y,hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp
      (SimpleGraph.edgeFinset_nonempty.mp (card_pos.mp hK))
    have ht := hφ.comp hψ
    let E j := refineSplit (e (φ (ψ j))) (u j)
    have hlabel (j) (a : A ⊕ Fin (2*1)) :
        c (φ (ψ j)) (returned (E j) a) = pairLabel A g a := by
      rcases a with a|i
      · exact hg _ a
      · exact hg' j i
    have hm : pairMask A g (.inr x) = pairMask A g (.inr y) := by
      change ({g x} : Finset Bool) = {g y}
      rw [(hF 0 x y hxy).1]
    have hu := pair_fixed (h.sub ht) P
      (W := fun j ↦ Fin (Fintype.card (X (φ (ψ j))) - 2*1)) E g hlabel
      ((ht.eventually hc).mono (fun j hj w ↦ hj (baseMap (u j) w)))
      ((ht.eventually hc).mono (fun j hj i ↦ hj (returned (u j) i)))
      (hoff.comp ht) (.inr x) (.inr y) hm (fun j ↦ (hF j x y hxy).2) hξ
    obtain ⟨j,hj,hj'⟩ := (hu.and (ht.eventually hhigh)).exists
    exact hj'.not_ge hj
  · refine eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦ ?_
    by_contra! hbad
    obtain ⟨φ,hφ,hp⟩ := exists_seq_forall_of_frequently hbad
    let E (j : ℕ) : X (φ j) ⊕ (A ⊕ Empty) ≃ V (φ j) :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumEmpty A Empty)).trans (e (φ j))
    have hlabel (j) (x : A ⊕ Empty) : c (φ j) (returned (E j) x) = pairLabel A Empty.elim x := by
      rcases x with a|v
      · exact hg _ a
      · exact v.elim
    have hu := pair_fixed (h.sub hφ) P (W := fun j ↦ X (φ j)) E Empty.elim hlabel
      (hφ.eventually hc) (Eventually.of_forall fun _ i ↦ i.elim)
      (hoff.comp hφ) (.inl a) (.inl b) rfl hp hξ
    obtain ⟨j,hj,hj'⟩ := (hu.and (hφ.eventually hhigh)).exists
    exact hj'.not_ge hj

#print axioms clean_if_high
end
end KiwiLean.P6b.TwoPart

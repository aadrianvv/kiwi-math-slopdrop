import KiwiLean.P6b.ColorFactor
import KiwiLean.P6b.TwoPartPairTax

/-! A single edge in either same-type region gives the factor 1/2.
This covers arbitrarily many isolates because their number is fixed
only after passing to a subsequence. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {p t C δ ρ σ ξ : ℝ} {H : ℝ → ℝ} {V W : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}

set_option maxHeartbeats 850000 in
theorem pair_fixed (h : Near 1 H p true ρ σ G c) (P : Params 1 H p true C δ)
    (e : ∀ j, W j ⊕ (A ⊕ I) ≃ V j) (g : I → Bool)
    (hg : ∀ j u, c j (returned (e j) u) = pairLabel A g u)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      δ*Fintype.card (V j))
    (hd : ∀ᶠ j in atTop, ∀ i : I, ((crossMiss (G j) (c j)
      (returned (e j) (.inr i))).card:ℝ) ≤ δ*Fintype.card (V j))
    (hoff : Tendsto (fun j ↦ offset p (Fintype.card (V j))
      (colorPart (c j) true).card) atTop (𝓝 t))
    (x y : A ⊕ I) (hxy : pairMask A g x = pairMask A g y)
    (he : ∀ j, (G j).Adj (returned (e j) x) (returned (e j) y)) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, rel 1 H p (G j) ≤ C * (exponential p (Fintype.card A) t / 2) + ξ := by
  obtain ⟨F,hF⟩ : ∃ F : SimpleGraph (A ⊕ I), F = SimpleGraph.edge x y := ⟨_,rfl⟩
  let J := pairMask A g
  let l := pairLabel A g
  have hne : x ≠ y := fun hh ↦ (he 0).ne (congrArg (returned (e 0)) hh)
  have hk : 1 ≤ F.edgeFinset.card := by
    refine card_pos.mpr ⟨Sym2.mk x y,SimpleGraph.mem_edgeFinset.mpr ?_⟩
    change F.Adj x y
    rw [hF]
    exact (SimpleGraph.edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩
  have ha (j : ℕ) (u w : A ⊕ I) (huw : F.Adj u w) :
      J u = J w ∧ (G j).Adj (returned (e j) u) (returned (e j) w) := by
    rw [hF] at huw
    rcases (SimpleGraph.edge_adj ..).mp huw with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact ⟨hxy,he j⟩
    · exact ⟨hxy.symm,(he j).symm⟩
  have hy : ∀ᶠ j in atTop, ∀ w ∈ tests F, ∀ i ∉ J w.1,
      δ * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ) := by
    filter_upwards [hd,close_pair h P] with j hj hpair
    rintro ⟨u,w⟩ htest i hi
    change i ∉ J u at hi
    have hw : i ∉ J w := by
      rcases (mem_filter.mp htest).2 with h'|h'
      · change u=w at h'
        rwa [← h']
      · rwa [← (ha j u w h').1]
    have hn (a : A ⊕ I) (hs : i ∉ J a) :
        c j (returned (e j) a) ≠ i ∧
        ((crossMiss (G j) (c j) (returned (e j) a)).card:ℝ) ≤ δ*Fintype.card (V j) := by
      rw [hg]
      refine ⟨fun h' ↦ hs (h' ▸ mask_mem g a),?_⟩
      rcases a with a|b
      · exact False.elim (hs (mem_univ i))
      · exact hj b
    exact hpair i _ _ (hn u hi).1 (hn w hw).1 (hn u hi).2 (hn w hw).2
  have hctrl := h.comparison P e l F J hc P.hδ (Eventually.of_forall ha) hy hk
  have hsum (j : ℕ) : ∑ i, (colorPart (c j) i).card = Fintype.card (V j) :=
    color_total (c j)
  have hl : 1/2 < p := by simpa only [Nat.cast_one,one_add_one_eq_two] using P.hl
  have hu : p < 1 := by simpa using P.hu
  have hw : Tendsto (fun j ↦ weightRatio 1 H (Fintype.card (V j)) (cap p (Fintype.card (V j)))
      (restore l (baseSize (e j) (c j)))) atTop (𝓝 (Real.exp (-slope p*t))) := by
    refine (pair_weight_limit P.prof hl hu h.order_top (m := fun j i ↦ (colorPart (c j) i).card)
      hsum hoff).congr' (Eventually.of_forall fun j ↦ ?_)
    rw [show (fun i ↦ (colorPart (c j) i).card) = restore l (baseSize (e j) (c j)) from
      funext (split_size (e j) (c j) l (hg j))]
  have hD : 0 < ∏ u, branchMass 1 p true (l u) :=
    prod_pos fun u _ ↦ (branch_minimizer P.prof P.ht P.hl P.hu true P.hI).1 _
  have hh := hctrl.upper hD (h.restored_limit e l) hw ξ hξ
  rw [← pair_tax A g hl hu t]
  exact hh

#print axioms pair_fixed
end
end KiwiLean.P6b.TwoPart

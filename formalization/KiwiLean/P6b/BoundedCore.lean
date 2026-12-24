import KiwiLean.P6b.ProbeEdgeBound

/-! Bounded exceptional-set reduction for an interior branch. The
subsequence is merely a tail shift after both uniform bounds. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Deletion Finset Filter
open scoped Classical Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
    [∀ j, DecidableEq (V j)] {I : Type} [Fintype I] [DecidableEq I]
    {t : ℕ} {p ρ δ : ℝ} {H : ℝ → ℝ}

theorem bounded_core (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (c : ∀ j, V j → I)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hρ : 0 < ρ)
    (hscore : ∀ᶠ j in atTop, ρ ≤ gridVolume (G j) / graphB t H (G j))
    (hδ : 0 < δ) :
    ∃ (φ : ℕ → ℕ) (L : ℕ) (b : ∀ j, V (φ j) → I)
      (e : ∀ j, Fin (Fintype.card (V (φ j))-L) ⊕ Fin L ≃ V (φ j)),
      StrictMono φ ∧ (∀ i, Tendsto (fun j ↦ partMass (b j) i) atTop (𝓝 (branchMass t p i₀ i))) ∧
      Tendsto (fun j ↦ editRate (G (φ j)) (b j)) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, ∀ x y, ((G (φ j)).comap (baseMap (e j))).Adj x y →
        b j (baseMap (e j) x) ≠ b j (baseMap (e j) y)) ∧
      ∀ᶠ j in atTop, ∀ x, ((crossMiss (G (φ j)) (b j) (baseMap (e j) x)).card:ℝ) ≤
        δ*Fintype.card (V (φ j)) := by
  obtain ⟨hb,hab,_,_,_⟩ := mass_equations ht hl hu
  obtain ⟨k,d,hd,hcharge⟩ := edge_loss_scale hb hab hρ
  let τ := min d (min δ (smallMass t p/8)) / 2
  have hτ : 0 < τ := half_pos (lt_min hd (lt_min hδ (by positivity)))
  have htau : 2*τ ≤ d ∧ 2*τ ≤ δ ∧ 2*τ ≤ smallMass t p/8 := by
    unfold τ
    rw [show 2*(min d (min δ (smallMass t p/8)) / 2) = min d (min δ (smallMass t p/8)) by ring]
    exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hv (i : I) : 2*τ < branchMass t p i₀ i := by
    unfold branchMass
    split <;> linarith only [htau.2.2,hb,hab]
  obtain ⟨K,hK⟩ := probe_bad_bounded h ht hl hu i₀ hI G c hn hx hm he hρ hscore hτ
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := relabel_small G c (branchMass t p i₀) hτ hv hm he
  let A (j) := (badVertices (G j) (c j) τ)ᶜ
  let L := K+2*k
  have hlarge : ∀ᶠ j in atTop, L < Fintype.card (V j) :=
    (hn.eventually (eventually_gt_atTop (L:ℝ))).mono fun _ hj ↦ Nat.cast_lt.mp hj
  have ha : ∀ᶠ j in atTop, 2*k ≤ (A j).card := by
    filter_upwards [hlarge,hK] with j hj hj'
    unfold A
    rw [card_compl]
    unfold L at hj
    omega
  have hg : ∀ᶠ j in atTop, ∀ u ∈ A j, ProbeGood (G j) (b j) (2*τ) u := by
    filter_upwards [hb₃] with j hj
    exact fun u hu ↦ hj u (mem_compl.mp hu)
  have he' := probe_edge_bounded h ht hl hu i₀ hI G b hn hx hb₁ hb₂ hρ hscore
    A ha hg htau.2.2 (hcharge _ htau.1)
  have hex : ∀ᶠ j in atTop, ∃ e : Fin (Fintype.card (V j)-L) ⊕ Fin L ≃ V j,
      (∀ x y, ((G j).comap (baseMap e)).Adj x y → b j (baseMap e x) ≠ b j (baseMap e y)) ∧
        ∀ x, ((crossMiss (G j) (b j) (baseMap e x)).card:ℝ) ≤ δ*Fintype.card (V j) := by
    filter_upwards [hlarge,hK,hg,he'] with j hj hj' hgood hcount
    have hL : ((A j)ᶜ).card + 2*((insideGraph (G j) (b j)).induce
        (↑(A j) : Set (V j))).edgeFinset.card ≤ L := by
      have hh : ((A j)ᶜ).card < K := by simpa only [A,compl_compl] using hj'
      unfold L
      omega
    obtain ⟨e,he₁,he₂⟩ := independent_selection (G j) (b j) (A j)
      (L := L) (by simpa only [Finset.card_compl] using hL) hj.le
    exact ⟨e,he₂,fun x ↦ (hgood _ (he₁ x)).1.trans
      (mul_le_mul_of_nonneg_right htau.2.1 (Nat.cast_nonneg _))⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hex
  let φ (j : ℕ) := M+j
  have hφ : StrictMono φ := by intro i j hij; unfold φ; omega
  choose e he₀ using fun j ↦ hM (φ j) (Nat.le_add_right M j)
  exact ⟨φ,L,fun j ↦ b (φ j),e,hφ,fun i ↦ (hb₁ i).comp hφ.tendsto_atTop,
    hb₂.comp hφ.tendsto_atTop,Eventually.of_forall fun j ↦ (he₀ j).1,
    Eventually.of_forall fun j ↦ (he₀ j).2⟩

#print axioms bounded_core
end
end KiwiLean.P6b.Spread

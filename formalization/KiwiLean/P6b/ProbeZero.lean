import KiwiLean.P6b.ProbeEndpoint
import KiwiLean.P6b.ProfileUpperTransfer
import KiwiLean.P6b.ProbeEdge

/-! Resolve the integer phase by testing any fixed number of internal
edges. Only one finite subgraph is used on each extracted subsequence. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {t : ℕ} {p C δ ρ σ ε : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

set_option maxHeartbeats 600000 in
theorem Near.edge_test (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (hd : ∀ᶠ j in atTop, ∀ x, ((crossMiss (G j) (c j) x).card:ℝ) ≤ δ*Fintype.card (V j))
    (hw : Tendsto (fun j ↦ classRatio t H p (c j)) atTop (𝓝 1))
    (k : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, k ≤ (insideGraph (G j) (c j)).edgeFinset.card →
      rel t H p (G j) ≤ C/((k:ℝ)+1) + ξ := by
  by_contra! hbad
  obtain ⟨φ,hφ,hp⟩ := exists_seq_forall_of_frequently
    (hbad.and_eventually (h.order_top.eventually (eventually_ge_atTop (2*k))))
  have hk (j) : k ≤ ((insideGraph (G (φ j)) (c (φ j))).induce
      (↑(univ : Finset (V (φ j))) : Set (V (φ j)))).edgeFinset.card := by
    rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := insideGraph (G (φ j)) (c (φ j))),
      filter_true_of_mem (fun _ _ ↦ subset_univ _)]
    exact (hp j).1.1
  obtain ⟨ψ,e,F,g,hψ,hK,_,hg,hF⟩ := fixed_edge_selection (V := fun j ↦ V (φ j))
    (fun j ↦ G (φ j)) (fun j ↦ c (φ j)) (fun _ ↦ univ) hk
    (fun j ↦ by rw [card_univ]; exact (hp j).2)
  have hτ := hφ.comp hψ
  have hr := (h.sub hτ).edge_fixed (W := fun j ↦ Fin (Fintype.card (V (φ (ψ j))) - 2*k)) P
    (hτ.eventually hd) (hw.comp hτ) e F g hF hg hK ξ hξ
  obtain ⟨j,hj⟩ := hr.exists
  exact (not_le_of_gt (hp (ψ j)).1.2) hj

theorem Near.zero (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (hd : ∀ᶠ j in atTop, ∀ x, ((crossMiss (G j) (c j) x).card:ℝ) ≤ δ*Fintype.card (V j))
    (hw : Tendsto (fun j ↦ classRatio t H p (c j)) atTop (𝓝 1))
    (hoff : Tendsto (fun j ↦ ((colorPart (c j) i₀).card:ℝ)-target t p (Fintype.card (V j)))
      atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ j in atTop, rel t H p (G j) ≤ (C+ε)*profileMax t p (Fintype.card (V j)) := by
  exact profile_upper_zero P.ht P.hl P.hu h.order_top hoff (zero_le_one.trans P.hC.le)
    (h.hcap.mono (fun j hj ↦ penalty_le_inside P.ht P.hI (G j) (c j) i₀ hj))
    (h.edge_test P hd hw) hε

#print axioms Near.edge_test
#print axioms Near.zero
end
end KiwiLean.P6b.Fibers

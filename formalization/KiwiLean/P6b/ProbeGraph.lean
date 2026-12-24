import KiwiLean.P6b.ProbeTransfer
import KiwiLean.P6b.BoundedCore

/-! The moving lattice upper bound for sequences with positive score.
No hypothesis about the phase or its arithmetic is needed. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {t : ℕ} {p ρ σ ε : ℝ} {H : ℝ → ℝ}

set_option maxHeartbeats 650000 in
theorem profile_graph_sequence (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hcap : ∀ᶠ j in atTop, density (G j) ≤ cap p (Fintype.card (V j)))
    (hρ : 0 < ρ)
    (hscore : ∀ᶠ j in atTop, ρ ≤ gridVolume (G j) / graphB t H (G j))
    (hσ : 0 < σ)
    (hratio : ∀ᶠ j in atTop, σ ≤ rel t H p (G j))
    (hε : 0 < ε) :
    ∀ᶠ j in atTop, rel t H p (G j) ≤ (1+ε)*profileMax t p (Fintype.card (V j)) := by
  let i₀ : Fin (t+1) := ⟨0,Nat.succ_pos t⟩
  have hI : Fintype.card (Fin (t+1)) = t+1 := Fintype.card_fin _
  obtain ⟨δ,P⟩ := params_exists h ht hl hu i₀ hI (lt_add_of_pos_right (1:ℝ) (half_pos hε))
  have hv := branch_exponential h ht hl hu G hn hx hρ hscore
  obtain ⟨c,hm,he⟩ := branch_partitions h ht hl hu i₀ hI G hn hx hv
  by_contra! hbad
  obtain ⟨ψ,hψ,hp⟩ := exists_seq_forall_of_frequently
    (hbad.and_eventually (hn.eventually (eventually_gt_atTop 0)))
  let _ : ∀ j, Nonempty (V (ψ j)) := fun j ↦ Fintype.card_pos_iff.mp (Nat.cast_pos.mp (hp j).2)
  obtain ⟨φ,L,b,e,hφ,hm',he',hi,hc⟩ :=
    bounded_core (V := fun j ↦ V (ψ j)) h ht hl hu i₀ hI (fun j ↦ G (ψ j))
      (fun j ↦ c (ψ j)) (hn.comp hψ) (hx.comp hψ) (fun i ↦ (hm i).comp hψ)
      (he.comp hψ) hρ (hψ.eventually hscore) (half_pos P.hδ)
  have hτ := hψ.comp hφ.tendsto_atTop
  have hnear : Near (V := fun j ↦ V (ψ (φ j))) t H p i₀ ρ σ (fun j ↦ G (ψ (φ j))) b :=
    ⟨hn.comp hτ,hx.comp hτ,hm',he',hτ.eventually hcap,hρ,hτ.eventually hscore,
      hσ,hτ.eventually hratio⟩
  obtain ⟨j,hj⟩ := hnear.core_test (W := fun j ↦ Fin (Fintype.card (V (ψ (φ j))) - L))
    P e hi hc (half_pos hε)
  rw [show 1+ε/2+ε/2 = 1+ε by ring] at hj
  exact (not_le_of_gt (hp (φ j)).1) hj

#print axioms profile_graph_sequence
end
end KiwiLean.P6b.Fibers

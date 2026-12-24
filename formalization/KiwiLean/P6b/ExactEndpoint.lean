import KiwiLean.P6b.ExactDiagonal

/-! Endpoint comparison retaining the exact factorial limit R rather
than specializing it to the zero-offset value one. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {t k : ℕ} {p C δ ρ σ R : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}


set_option maxHeartbeats 550000 in
private theorem edge_fixed_limit (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (hd : ∀ᶠ j in atTop, ∀ x, ((crossMiss (G j) (c j) x).card:ℝ) ≤ δ*Fintype.card (V j))
    (hw : Tendsto (fun j ↦ classRatio t H p (c j)) atTop (𝓝 R))
    (e : ∀ j, W j ⊕ U ≃ V j) (F : SimpleGraph U) (g : U → I)
    (he : ∀ j u w, F.Adj u w → g u = g w ∧
      (G j).Adj (returned (e j) u) (returned (e j) w))
    (hg : ∀ j u, c j (returned (e j) u) = g u)
    (hk : k ≤ F.edgeFinset.card) (ξ : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, rel t H p (G j) ≤ C*(R/((k:ℝ)+1)) + ξ := by
  let J (u : U) : Finset I := {g u}
  have ha (j) (u w : U) (hu : F.Adj u w) :
      J u = J w ∧ (G j).Adj (returned (e j) u) (returned (e j) w) := by
    obtain ⟨h₁,h₂⟩ := he j u w hu
    exact ⟨congrArg (fun i : I ↦ ({i} : Finset I)) h₁,h₂⟩
  have hs : ∀ᶠ j in atTop, ∀ i, smallMass t p / 2 < partMass (c j) i :=
    eventually_all.mpr fun i ↦ (h.hm i).eventually_const_lt (P.lb i)
  have hy : ∀ᶠ j in atTop, ∀ w ∈ tests F, ∀ i ∉ J w.1,
      δ * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ) := by
    filter_upwards [hd,hs,h.hn.eventually (eventually_gt_atTop 0)] with j hj hm hn
    rintro ⟨u,w⟩ htest i hi
    change i ∉ J u at hi
    have hu : c j (returned (e j) u) ≠ i := by
      rw [hg]
      exact Ne.symm (fun he' ↦ hi (mem_singleton.mpr he'))
    have hw' : c j (returned (e j) w) ≠ i := by
      rcases (mem_filter.mp htest).2 with h'|h'
      · change u=w at h'
        rwa [← h']
      · exact fun he' ↦ hi (by rw [(ha j u w h').1]; exact mem_singleton.mpr (he'.symm.trans (hg j w)))
    let x := returned (e j) u
    let y := returned (e j) w
    have hh : ((colorPart (c j) i).card:ℝ) ≤ ((pairNeighbors (G j) (c j) x y i).card:ℝ) +
        ((crossMiss (G j) (c j) x).card:ℝ) + ((crossMiss (G j) (c j) y).card:ℝ) := by
      exact_mod_cast pair_neighbors_lower (G j) (c j) x y i hu hw'
    have hmass : smallMass t p / 2 < ((colorPart (c j) i).card:ℝ)/Fintype.card (V j) := hm i
    change δ * Fintype.card (V j) ≤ ((pairNeighbors (G j) (c j) x y i).card:ℝ)
    linarith only [hh,hj x,hj y,(lt_div_iff₀ hn).mp hmass,mul_le_mul_of_nonneg_right P.small hn.le]
  have hc := h.comparison P e g F J (hd.mono (fun j hj w ↦ hj (baseMap (e j) w)))
    P.hδ (Eventually.of_forall ha) hy hk
  let D := ∏ u, branchMass t p i₀ (g u)
  have hD : 0 < D := prod_pos fun _ _ ↦ (branch_minimizer P.prof P.ht P.hl P.hu i₀ P.hI).1 _
  have hw' : Tendsto (fun j ↦ weightRatio t H (Fintype.card (V j)) (cap p (Fintype.card (V j)))
      (restore g (baseSize (e j) (c j)))) atTop (𝓝 R) := by
    refine hw.congr' (Eventually.of_forall fun j ↦ ?_)
    unfold classRatio
    rw [show (fun i ↦ (colorPart (c j) i).card) = restore g (baseSize (e j) (c j)) from
      funext (split_size (e j) (c j) g (hg j))]
  have hh := hc.upper hD (h.restored_limit e g) hw' ξ hξ
  simp only [J,sum_singleton] at hh
  have hcancel : C * (R*(D/((k:ℝ)+1)/D)) = C*(R/((k:ℝ)+1)) := by field_simp
  rw [hcancel] at hh
  exact hh


set_option maxHeartbeats 600000 in
theorem edge_test_limit (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (hd : ∀ᶠ j in atTop, ∀ x, ((crossMiss (G j) (c j) x).card:ℝ) ≤ δ*Fintype.card (V j))
    (hw : Tendsto (fun j ↦ classRatio t H p (c j)) atTop (𝓝 R))
    (k : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, k ≤ (insideGraph (G j) (c j)).edgeFinset.card →
      rel t H p (G j) ≤ C*(R/((k:ℝ)+1)) + ξ := by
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
  have hr := edge_fixed_limit (h.sub hτ) (W := fun j ↦ Fin (Fintype.card (V (φ (ψ j))) - 2*k)) P
    (hτ.eventually hd) (hw.comp hτ) e F g hF hg hK ξ hξ
  obtain ⟨j,hj⟩ := hr.exists
  exact (not_le_of_gt (hp (ψ j)).1.2) hj


#print axioms edge_test_limit
end
end KiwiLean.P6b.Exact

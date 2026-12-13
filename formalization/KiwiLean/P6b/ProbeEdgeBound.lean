import KiwiLean.P6b.ProbeEdge

/-! A positive normalized graph score actually bounds the *number* of
internal edges on the good vertices. Selecting a matching is unnecessary,
because the simultaneous probe accepts arbitrary internal graphs. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers KiwiLean.P6b.Deletion Finset Filter
open scoped Classical Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
    [∀ j, DecidableEq (V j)] {I : Type} [Fintype I] [DecidableEq I]
    {t k : ℕ} {p ρ δ : ℝ} {H : ℝ → ℝ}

theorem probe_edge_bounded (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (c : ∀ j, V j → I)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hρ : 0 < ρ)
    (hscore : ∀ᶠ j in atTop, ρ ≤ gridVolume (G j) / graphB t H (G j))
    (A : ∀ j, Finset (V j)) (ha : ∀ᶠ j in atTop, 2*k ≤ (A j).card)
    (hg : ∀ᶠ j in atTop, ∀ u ∈ A j, ProbeGood (G j) (c j) δ u)
    (hδ : δ ≤ smallMass t p/8)
    (hcharge : ∀ (v z : Fin (2*k) → ℝ),
      (∀ u, v u = largeMass t p ∨ v u = smallMass t p) → (∀ u, v u-δ ≤ z u) →
      (∏ u, v u)/((k:ℝ)+1) < ρ * ∏ u, deletionMultiplier (largeMass t p) (smallMass t p) (z u)) :
    ∀ᶠ j in atTop, ((insideGraph (G j) (c j)).induce (↑(A j) : Set (V j))).edgeFinset.card < k := by
  obtain ⟨hb,hab,_,_,_⟩ := mass_equations ht hl hu
  by_contra! hbad
  obtain ⟨ψ,hψ,hpψ⟩ := exists_seq_forall_of_frequently (hbad.and_eventually (ha.and hg))
  obtain ⟨θ,e,F,g,hθ,hk,hmem,hcol,hadj⟩ :=
    fixed_edge_selection (V := fun j ↦ V (ψ j)) (fun j ↦ G (ψ j)) (fun j ↦ c (ψ j))
      (fun j ↦ A (ψ j)) (k := k) (fun j ↦ (hpψ j).1) (fun j ↦ (hpψ j).2.1)
  let τ := ψ ∘ θ
  let W (j : ℕ) := Fin (Fintype.card (V (τ j))-2*k)
  have hτ : Tendsto τ atTop atTop := hψ.comp hθ
  let v := branchMass t p i₀
  obtain ⟨φ,z,_,_,hφ,_,hz,_,_,_⟩ :=
    probe_subseq (V := fun j ↦ V (τ j)) (W := W) (fun j ↦ G (τ j)) e
      (fun j ↦ c (τ j)) v (fun i ↦ (hm i).comp hτ)
  let σ := τ ∘ φ
  have hσ : Tendsto σ atTop atTop := hτ.comp hφ.tendsto_atTop
  have hgood (j u) : ProbeGood (G (σ j)) (c (σ j)) δ (returned (e (φ j)) u) :=
    (hpψ (θ (φ j))).2.2 _ (hmem (φ j) u)
  have hlabel (j u) : c (σ j) (returned (e (φ j)) u) = g u := hcol (φ j) u
  have hnz (u) : v (g u)-δ ≤ z u := by
    refine le_of_tendsto_of_tendsto' (((hm (g u)).comp hσ).sub_const δ) (hz u) (fun j ↦ ?_)
    have hh := good_nonadj _ _ _ (hgood j u)
    rw [hlabel] at hh
    exact hh
  have hv (u) : v (g u) = largeMass t p ∨ v (g u) = smallMass t p := by
    unfold v branchMass
    split <;> simp
  have hstrict := hcharge (fun u ↦ v (g u)) z hv hnz
  let η := smallMass t p/4
  have hη : 0 < η := by unfold η; positivity
  have hpart : ∀ᶠ j in atTop, ∀ i, η+δ+δ ≤ partMass (c (σ j)) i := by
    refine eventually_all.mpr fun i ↦ ?_
    have hh : η+δ+δ < branchMass t p i₀ i := by
      unfold η branchMass
      split <;> linarith only [hb,hab,hδ]
    exact (((hm i).comp hσ).eventually_const_lt hh).mono (fun _ hj ↦ hj.le)
  let J (u) : Finset I := {g u}
  have hlink : ∀ᶠ j in atTop, ∀ u w, F.Adj u w →
      J u = J w ∧ (G (σ j)).Adj (returned (e (φ j)) u) (returned (e (φ j)) w) := by
    refine Eventually.of_forall fun j u w h' ↦ ?_
    obtain ⟨heq,hh⟩ := hadj (φ j) u w h'
    exact ⟨by unfold J; rw [heq],hh⟩
  have hsize : ∀ᶠ j in atTop, ∀ w ∈ tests F, ∀ i ∉ J w.1,
      η * Fintype.card (V (σ j)) ≤ ((pairNeighbors (G (σ j)) (c (σ j))
        (returned (e (φ j)) w.1) (returned (e (φ j)) w.2) i).card:ℝ) := by
    filter_upwards [hpart] with j hj
    intro w hw i hi
    have hg' : g w.1 = g w.2 := by
      rcases (mem_filter.mp hw).2 with h'|h'
      · exact congrArg g h'
      · exact (hadj (φ j) _ _ h').1
    have hi' : g w.1 ≠ i := fun h' ↦ hi (mem_singleton.mpr h'.symm)
    refine good_common _ _ _ _ (hgood j w.1) (hgood j w.2) _ ?_ ?_ (hj i)
    · rw [hlabel]
      exact hi'
    · rw [hlabel,← hg']
      exact hi'
  have hh := probe_loss (V := fun j ↦ V (σ j)) (W := fun j ↦ W (φ j)) h ht hl hu i₀ hI
    (fun j ↦ G (σ j)) (fun j ↦ e (φ j)) F J (fun j ↦ c (σ j))
    (hn.comp hσ) (hx.comp hσ) (fun i ↦ (hm i).comp hσ) (he.comp hσ)
    hρ (hσ.eventually hscore) hz hη hlink hsize hk
  simp only [J,sum_singleton] at hh
  exact hstrict.not_ge hh

#print axioms probe_edge_bounded
end
end KiwiLean.P6b.Spread

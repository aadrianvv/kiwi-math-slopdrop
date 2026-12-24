import KiwiLean.P6b.EvaluatedDeletions
import KiwiLean.P6b.BranchScore

/-! P6b §3: a sequence of deletion records with positive normalized
score eventually has independent parts with uniformly few missing
cross edges. Both deletion checks are evaluated on the records. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

/-- Only the record hypotheses are assumed. In particular neither a
partition, a fiber comparison nor a one- and two-vertex limit inequality
is an additional input. The color type and the small class are arbitrary. -/
theorem graph_record_core {H : ℝ → ℝ} {t : ℕ} {p ρ : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {I : Type} [Fintype I] [DecidableEq I] (i₀ : I) (hI : Fintype.card I = t+1)
    (g : ℕ → GraphPoint) (large : ∀ j, 2 < (g j).n)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (g j) 4 (ε j))
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hρ : 0 < ρ) (hscore : ∀ᶠ j in atTop, ρ ≤ GraphPoint.score t H (g j)) :
    ∃ (d : ∀ j, (g j).V → I) (Δ : ℕ → ℕ),
      PartLimits (v := branchMass t p i₀) g d ∧
      Tendsto (fun j ↦ (Δ j:ℝ) / (g j).n) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, ∀ u, (crossMiss (g j).graph (d j) u).card ≤ Δ j) ∧
      (∀ᶠ j in atTop, ∀ u w, (g j).graph.Adj u w → d j u ≠ d j w) := by
  let : Nonempty I := ⟨i₀⟩
  let v := branchMass t p i₀
  have hnR : Tendsto (fun j ↦ ((g j).n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨hv,hs,_,hentropy⟩ := branch_minimizer h ht hl hu i₀ hI
  obtain ⟨hb,hab,_⟩ := mass_equations ht hl hu
  have hratio : ∀ᶠ j in atTop, (1:ℝ) ≤ gridVolume (g j).graph / graphB t H (g j).graph := by
    have hB := graphB_pos (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph)
      H ht hl hu hnR hp
    filter_upwards [hscore,hB] with j hj hjB
    have hlog : 0 < Real.log (gridVolume (g j).graph / graphB t H (g j).graph) :=
      hρ.trans_le hj
    exact le_of_not_gt (fun hlt ↦ hlog.not_ge (Real.log_nonpos
      (div_nonneg (gridVolume_nonneg _) hjB.le) hlt.le))
  have hexp := exponential_of_score (α := (t:ℝ)/2) (U := fun j ↦ (g j).vol)
    (profile_strict h ht hl hu).hasDerivAt.continuousAt
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu) (by positivity)
    hnR hp zero_lt_one hratio
  have hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
      ((∑ i, v i*Real.log (v i))-e)) ≤ (g j).vol := by
    intro e he'
    dsimp only [v]
    rw [neg_eq_iff_eq_neg.mp hentropy]
    exact hexp e he'
  obtain ⟨c,hc,hm⟩ := branch_partitions_of_score h ht hl hu i₀ hI
    (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph) hnR hp zero_lt_one hratio
  have h₁ := oneDeletion_of_records (v := v) g c ⟨hc,hm⟩ hv hs h ht hl hu
    (fun j ↦ lt_trans (by decide : 1 < 2) (large j)) ε he hr hn hp hvol
  have hsp := oneDeletion_sparse (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph)
    c i₀ hb hab hc h₁
  have hfix (i : I) :
      deletionMultiplier (largeMass t p) (smallMass t p) (v i) = v i := by
    dsimp only [v,branchMass]
    split
    · exact deletionMultiplier_bottom hb hab
    · exact deletionMultiplier_top (hb.trans hab)
  obtain ⟨d,Δ,hd,hde,hΔ,hcross,hind⟩ := reassign_independent
    (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph) c v hv hc hm hsp
    (fun d hd he' ↦ twoDeletion_of_records (v := v) g d ⟨hd,he'⟩ hv hs
      h ht hl hu large ε he hr hn hp hvol hfix)
  exact ⟨d,Δ,⟨hd,hde⟩,hΔ,hcross,hind⟩

#print axioms graph_record_core
end
end KiwiLean.P6b

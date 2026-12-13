import KiwiLean.P6b.ProbeFrame
import KiwiLean.P6b.SpreadAbsorb

/-! Always choose an actual negligible-neighbor class: prefer one of
the large classes. Thus the zero-offset repair changes no part size. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    {t : ℕ} {p C δ ρ σ η : ℝ} {H : ℝ → ℝ} {i₀ : I}
    {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

theorem Near.assign (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ)
    (e : ∀ j, W j ⊕ U ≃ V j) (J : U → Finset I) {z : U → ℝ}
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u)))
    (hη : 0 < η)
    (hsize : ∀ᶠ j in atTop, ∀ w ∈ tests (⊥ : SimpleGraph U), ∀ i ∉ J w.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ)) :
    ∃ g : U → I, (∀ u, g u ∈ J u) ∧
      (∀ u, branchMass t p i₀ (g u) ≤ ∑ i ∈ J u, branchMass t p i₀ i) ∧
      ∀ u, (∑ i ∈ J u, branchMass t p i₀ i) = branchMass t p i₀ (g u) ∨
        branchMass t p i₀ (g u) = largeMass t p := by
  have hh := probe_loss P.prof P.ht P.hl P.hu i₀ P.hI G e ⊥ J c h.hn h.hx h.hm h.he
    h.hρ h.hscore hz hη (by simp) hsize (Nat.zero_le _)
  have hp : 0 < ρ * (∏ u, deletionMultiplier (largeMass t p) (smallMass t p) (z u)) :=
    mul_pos h.hρ (prod_pos fun _ _ ↦ Real.exp_pos _)
  have hn (u : U) : (J u).Nonempty := by
    by_contra he
    have hz' : (∏ w, ∑ i ∈ J w, branchMass t p i₀ i) = 0 :=
      prod_eq_zero (mem_univ u) (by simp [not_nonempty_iff_eq_empty.mp he])
    rw [hz',zero_div] at hh
    exact (not_le_of_gt hp) hh
  have ht (u : U) : ∃ i ∈ J u, J u = {i} ∨ i ≠ i₀ := by
    by_cases h' : ∃ i ∈ J u, i ≠ i₀
    · obtain ⟨i,hi,hi'⟩ := h'
      exact ⟨i,hi,.inr hi'⟩
    push Not at h'
    obtain ⟨i,hi⟩ := hn u
    refine ⟨i,hi,.inl ?_⟩
    ext x
    exact ⟨fun hx ↦ mem_singleton.mpr ((h' x hx).trans (h' i hi).symm),
      fun hx ↦ (mem_singleton.mp hx).symm ▸ hi⟩
  choose g hg hg' using ht
  have hv := (branch_minimizer P.prof P.ht P.hl P.hu i₀ P.hI).1
  refine ⟨g,hg,fun u ↦ single_le_sum (fun i _ ↦ (hv i).le) (hg u),?_⟩
  intro u
  rcases hg' u with hu|hu
  · left; rw [hu,sum_singleton]
  · right; simp [branchMass,hu]

#print axioms Near.assign
end
end KiwiLean.P6b.Fibers

import KiwiLean.P6b.ProfileProbeLoss
import KiwiLean.P6b.ProbeSubsequence
import KiwiLean.P6b.EndpointSelection
import KiwiLean.P6b.ProbeLoss

/-! Any fixed positive distance from all ideal types can occur on
only boundedly many vertices at positive normalized volume. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers KiwiLean.P6b.Deletion Finset Filter
open scoped Classical Topology
noncomputable section

def typeDistance {V I : Type} [Fintype V] (G : SimpleGraph V) (c : V → I)
    (u : V) (i : I) : ℝ :=
  neighborMass G c u i + ((outsideMiss G c u i).card:ℝ)/Fintype.card V

def badVertices {V I : Type} [Fintype V] (G : SimpleGraph V) (c : V → I)
    (δ : ℝ) : Finset V :=
  univ.filter (fun u ↦ ∀ i, δ < typeDistance G c u i)

theorem mem_badVertices {V I : Type} [Fintype V] {G : SimpleGraph V} {c : V → I}
    {δ : ℝ} {u : V} :
    u ∈ badVertices G c δ ↔ ∀ i, δ < typeDistance G c u i := by
  simp only [badVertices,mem_filter,mem_univ,true_and]

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
    [∀ j, DecidableEq (V j)] {I : Type} [Fintype I] [DecidableEq I]
    {t : ℕ} {p ρ δ : ℝ} {H : ℝ → ℝ}

theorem probe_bad_bounded (h : Scalar.Profile H) (ht : 1 ≤ t)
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
    ∃ k : ℕ, ∀ᶠ j in atTop, (badVertices (G j) (c j) δ).card < k := by
  obtain ⟨hb,hab,_,_,_⟩ := mass_equations ht hl hu
  obtain ⟨k,hk⟩ := bad_loss_scale hb hab i₀ hδ hρ
  refine ⟨k,?_⟩
  by_contra! hbad
  obtain ⟨ψ,hψ,hpψ⟩ := exists_seq_forall_of_frequently hbad
  let W (j : ℕ) := Fin (Fintype.card (V (ψ j))-k)
  have ex (j : ℕ) : ∃ e : W j ⊕ Fin k ≃ V (ψ j),
      ∀ u, returned e u ∈ badVertices (G (ψ j)) (c (ψ j)) δ :=
    bad_selection _ (hpψ j)
  choose e he' using ex
  obtain ⟨φ,z,J,η,hφ,hη,hz,hJ,hw,hsize⟩ :=
    probe_subseq (V := fun j ↦ V (ψ j)) (W := W) (fun j ↦ G (ψ j)) e
      (fun j ↦ c (ψ j)) (branchMass t p i₀) (fun i ↦ (hm i).comp hψ)
  let τ := ψ ∘ φ
  have hτ : Tendsto τ atTop atTop := hψ.comp hφ.tendsto_atTop
  have hdist (u : Fin k) (i : I) (hi : J u = {i}) :
      branchMass t p i₀ i + δ ≤ z u := by
    have hh := hw u i (by simp [hi])
    have hd := hh.add (((hz u).add hh).sub ((hm i).comp hτ))
    rw [add_zero,zero_add] at hd
    have hlo : δ ≤ z u - branchMass t p i₀ i := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hd (fun j ↦ ?_)
      have h' := mem_badVertices.mp (he' (φ j) u) i
      rw [typeDistance,outsideMiss_eq] at h'
      exact h'.le
    linarith only [hlo]
  have hstrict := hk J z hJ hdist
  have hh := probe_loss (V := fun j ↦ V (τ j)) (W := fun j ↦ W (φ j)) h ht hl hu i₀ hI
    (fun j ↦ G (τ j)) (fun j ↦ e (φ j)) ⊥ J (fun j ↦ c (τ j))
    (hn.comp hτ) (hx.comp hτ) (fun i ↦ (hm i).comp hτ) (he.comp hτ)
    hρ (hτ.eventually hscore) hz hη (Eventually.of_forall fun _ _ _ h' ↦ False.elim h')
    hsize (k := 0) (Nat.zero_le _)
  rw [Nat.cast_zero,zero_add,div_one] at hh
  exact hstrict.not_ge hh

#print axioms probe_bad_bounded
end
end KiwiLean.P6b.Spread

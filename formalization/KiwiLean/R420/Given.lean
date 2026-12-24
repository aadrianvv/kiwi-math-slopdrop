module

public import KiwiLean.R420.GivenDetection

/-! # The given-coordinate conclusions from three face-ring properties

These statements isolate the remaining inputs on arbitrary centered
simplicial polytopes. The odd section requires only socle duality. -/
public section
noncomputable section
namespace KiwiLean.R420
open Origin P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module
set_option autoImplicit false
universe u

@[expose] def DualityIn (d : ℕ) :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (Δ : Complex V) (θ : Fin d → V → ℝ),
    Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))) → Centered θ →
    finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1 →
    ∃ tr, Socle (linear Δ θ) d tr

@[expose] def InjectivityIn (d k : ℕ) :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (Δ : Complex V) (θ : Fin d → V → ℝ),
    Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))) → Centered θ →
    finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1 →
    Regular (linear Δ θ ^ (k+1)) ((descend Δ θ 1)^2) ∧ Natural.Links Δ θ k (descend Δ θ 1)

variable {V : Type u} [DecidableEq V] [Fintype V] {d s : ℕ}
    {Δ Γ : Complex V} {p q : V → Fin d → ℝ}
    (even : DualityIn.{u} d) (odd : DualityIn.{u} (d-1)) (inj : InjectivityIn.{u} d (s-2))
    (hs : 2 ≤ s) (hd : d = 2*s)

include even odd inj hs hd

theorem given_recovery
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (full : finrank ℝ (Submodule.span ℝ (Set.range (augmented p))) = d+1)
    (cut : ∀ t, Δ.Missing t → t.card ≤ s+1) :
    affine Δ p 1 = Submodule.span ℝ {r | ∃ f ∈ affine Δ p s,
      ∃ l : List V, l.length = s-1 ∧ partials l f = r} := by
  let θ := fun i v => p v i
  have det : Detects (Δ.reduced (augmented p)) (s-2+1) := by
    refine Origin.detects (p:=θ) (no_extra boundary full ?_ (by omega) ?_ odd)
    · exact fun t ht => (cut t ht).trans (by omega)
    intro a z
    have b : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 (translate θ a)))) := by
      rw [translate_span]
      exact boundary
    have dim : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 (translate θ a)))) = d+1 := by
      rw [translate_span]
      exact full
    have r := inj _ _ _ b z dim
    exact ⟨even _ _ _ b z dim,r.1,r.2⟩
  rw [show s-2+1 = s-1 by omega] at det
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ s)] using
    (affine_recovery_iff Δ p (s-1)).mpr det

theorem given_reconstruction
    (a : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (b : Boundary Γ (Submodule.span ℝ (Set.range (augmented q))))
    (fp : finrank ℝ (Submodule.span ℝ (Set.range (augmented p))) = d+1)
    (fq : finrank ℝ (Submodule.span ℝ (Set.range (augmented q))) = d+1)
    (ha : ∀ t, Δ.Missing t → t.card ≤ s+1) (hb : ∀ t, Γ.Missing t → t.card ≤ s+1)
    (same : affine Δ p s = affine Γ q s) :
    ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ i, e (p i) = q i := by
  apply equiv_of_affine (Δ:=Δ) (Γ:=Γ)
  rw [given_recovery even odd inj hs hd a fp ha,
    given_recovery even odd inj hs hd b fq hb,same]

#print axioms given_recovery
#print axioms given_reconstruction
end KiwiLean.R420

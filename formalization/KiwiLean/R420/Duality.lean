module

public import KiwiLean.R420.PolytopeSocle
public import KiwiLean.R420.Given

/-! # Reduction of natural reconstruction to the two Lefschetz maps

Duality for the polytope and its separating section now follows directly
from the exposed-face description, via a shelling and evaluation on a
common fiber. -/
public section
noncomputable section
namespace KiwiLean.R420
open P26a.FaceRing Module
set_option autoImplicit false
universe u

theorem polytope_duality (d : ℕ) : DualityIn.{u} d :=
  fun _ _ _ _ _ h z full => polytope_socle h z full

variable {V : Type u} [DecidableEq V] [Fintype V] {d s : ℕ}
    {Δ Γ : Complex V} {p q : V → Fin d → ℝ}
    (inj : InjectivityIn.{u} d (s-2)) (hs : 2 ≤ s) (hd : d = 2*s)

include inj hs hd

theorem recovery_of_injectivity
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (full : finrank ℝ (Submodule.span ℝ (Set.range (augmented p))) = d+1)
    (cut : ∀ t, Δ.Missing t → t.card ≤ s+1) :
    affine Δ p 1 = Submodule.span ℝ {r | ∃ f ∈ affine Δ p s,
      ∃ l : List V, l.length = s-1 ∧ partials l f = r} :=
  given_recovery (polytope_duality _) (polytope_duality _) inj hs hd boundary full cut

theorem reconstruction_of_injectivity
    (a : Boundary Δ (Submodule.span ℝ (Set.range (augmented p))))
    (b : Boundary Γ (Submodule.span ℝ (Set.range (augmented q))))
    (fp : finrank ℝ (Submodule.span ℝ (Set.range (augmented p))) = d+1)
    (fq : finrank ℝ (Submodule.span ℝ (Set.range (augmented q))) = d+1)
    (ha : ∀ t, Δ.Missing t → t.card ≤ s+1) (hb : ∀ t, Γ.Missing t → t.card ≤ s+1)
    (same : affine Δ p s = affine Γ q s) :
    ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ i, e (p i) = q i :=
  given_reconstruction (polytope_duality _) (polytope_duality _) inj hs hd a b fp fq ha hb same

#print axioms polytope_duality
#print axioms recovery_of_injectivity
#print axioms reconstruction_of_injectivity
end KiwiLean.R420

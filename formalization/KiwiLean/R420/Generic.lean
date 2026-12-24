module

public import KiwiLean.R420.Detection
public import KiwiLean.R420.Anisotropy
public import KiwiLean.R420.Transfer
public import KiwiLean.R420.Reconstruction

public section

/-! # The generic middle-stress theorem

For a mod-two homology sphere with no missing face of dimension greater
than s, in a generic real embedding in dimension 2s, derivatives of order
s−1 of the affine s-stresses span the affine dependencies. Thus the
stress space alone determines the labeled affine configuration.
-/
noncomputable section
namespace KiwiLean.R420
open P26a.FaceRing P26a.FaceRing.Canonical P26a.FaceRing.Stars P26a.Koszul
open P26a.RigidityMatrix MvPolynomial
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] [Fintype V] {d s : ℕ}
    {Δ Γ : P26a.FaceRing.Complex V} {p q : V → Fin d → ℝ}

theorem generic_detection (hs : 2 ≤ s) (hd : d = 2*s)
    (h : Complex.HomologySphere d Δ) (cut : Bounded Δ (s+1)) (g : Generic p) :
    Detects (Δ.reduced (augmented p)) (s-1) := by
  apply transfer Δ p g
  let θ := parameters d V ℚ
  let _ : HomologyField (Functions d V ℚ) := ⟨Or.inl inferInstance⟩
  have piv := generic_pivots ℚ h
  let _ := Canonical.finite piv.interpolate
  obtain ⟨tr,soc⟩ := sphere_socle h piv
  apply detection soc (by omega) _ (generic_variation Δ d ℚ) (by rwa [show s-1+2 = s+1 by omega])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
  intro a ha zero
  rw [← component] at ha
  obtain ⟨f,hf,rfl⟩ := ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply generic_anisotropy h (show d = s+s by omega) ((mem_homogeneousSubmodule _ _).mp hf)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Canonical.project Δ θ (f^2) = 0
  rw [map_pow]
  exact zero

theorem generic_recovery (hs : 2 ≤ s) (hd : d = 2*s)
    (h : Complex.HomologySphere d Δ)
    (cut : ∀ t, Δ.Missing t → t.card ≤ s+1) (g : Generic p) :
    affine Δ p 1 = Submodule.span ℝ {r | ∃ f ∈ affine Δ p s,
      ∃ l : List V, l.length = s-1 ∧ partials l f = r} := by
  have det := generic_detection hs hd h cut g
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ s)] using
    (affine_recovery_iff Δ p (s-1)).mpr det

theorem generic_reconstruction (hs : 2 ≤ s) (hd : d = 2*s)
    (a : Complex.HomologySphere d Δ) (b : Complex.HomologySphere d Γ)
    (ha : ∀ t, Δ.Missing t → t.card ≤ s+1) (hb : ∀ t, Γ.Missing t → t.card ≤ s+1)
    (gp : Generic p) (gq : Generic q) (same : affine Δ p s = affine Γ q s) :
    ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), ∀ i, e (p i) = q i := by
  apply equiv_of_affine (Δ:=Δ) (Γ:=Γ)
  rw [generic_recovery hs hd a ha gp,generic_recovery hs hd b hb gq,same]

#print axioms generic_detection
#print axioms generic_recovery
#print axioms generic_reconstruction
end KiwiLean.R420

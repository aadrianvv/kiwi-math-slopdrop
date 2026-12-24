module

public import KiwiLean.P26a.TopDegree

public section

/-!
# Rigidity with the remaining external inputs separated

Finite dimensionality and the top dimension of the canonical quotient
have been derived. What remains of the standard face-ring theorem is
the regularity of the five parameters and the absence of lower socle
elements. The sum-of-variables anisotropy assertion is separate.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

open RigidityMatrix

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {Δ : Complex V} {d : ℕ}

@[expose] def Regularity : Prop :=
  ∀ {W : Type u} [DecidableEq W] [Fintype W] (Γ : Complex W),
    Complex.HomologySphere 5 Γ → Γ.Regular 5 (parameters W)

@[expose] def LowerSocle : Prop :=
  ∀ {W : Type u} [DecidableEq W] [Fintype W] (Γ : Complex W),
    Complex.HomologySphere 5 Γ → NoLowerSocle (linear Γ (parameters W))

theorem face_ring (reg : Regularity.{u}) (low : LowerSocle.{u}) : FaceRingTheorem.{u} := by
  intro W _ _ Γ h
  have interp := interpolate h.homology.dim
  exact ⟨reg Γ h, finite interp, top_dimension h interp (low Γ h), low Γ h⟩

theorem rigidity_and_counts (reg : Regularity.{u}) (low : LowerSocle.{u}) (kx : KaruXiao.{u})
    (hd : 5 ≤ d) (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge (d+1) ∧ d+2 ≤ Fintype.card V ∧
      (d+1) * Fintype.card V - (d+2).choose 2 ≤ Δ.edgeCount ∧ g₁ V d ≤ Δ.g₂ d := by
  obtain ⟨rigid, edge, g⟩ := rigidity (face_ring reg low) kx hd h small
  exact ⟨rigid, h.homology.vertex_bound (by omega) small, edge, g⟩

#print axioms face_ring
#print axioms rigidity_and_counts

end KiwiLean.P26a.FaceRing.Canonical

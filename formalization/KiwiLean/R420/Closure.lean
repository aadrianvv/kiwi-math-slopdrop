module

public import KiwiLean.R420.Squares
public import KiwiLean.R420.Product

/-! # Multiplication on the invisible forms, AFFINE §2

The only Lefschetz inputs here are injectivity of ℓ² on degree s−1
and injectivity of ℓ on each vertex image in degree s. No definiteness
of a real bilinear form is needed. -/
public section
noncomputable section
namespace KiwiLean.R420.Natural
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V K : Type*} [Field K] [CharZero K] [Fintype V] [DecidableEq V] {d k : ℕ}
    {Δ : P26a.FaceRing.Complex V} {θ : Fin d → V → K}
    {tr : Canonical.Ring Δ θ →ₗ[K] K}
    [FiniteDimensional K (Canonical.Ring Δ θ)]
    {l : Canonical.Ring Δ θ}
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ

theorem closure (soc : Socle U d tr) (hd : d = k+2+(k+2))
    (cut : Bounded Δ (k+3)) (hl : l ∈ U) (r : Regular (U^(k+1)) (l^2))
    (links : Links Δ θ k l) : Nonempty (Table (hidden U (k+1) l) l) := by
  apply table
  · exact ⟨hl,fun a ha => ⟨a,ha,rfl⟩⟩
  · intro a ha
    have e := regular_one soc (by omega) r ⟨a.val,a.property.1⟩ ha
    have z := congrArg Subtype.val e
    exact Subtype.ext z
  apply polarize
  rintro x ⟨hx,inv⟩
  obtain ⟨z,hz,eq,hi⟩ := square_invisible soc hd cut hl r links hx inv
  exact ⟨z,⟨hz,hi⟩,eq⟩

#print axioms closure
end KiwiLean.R420.Natural

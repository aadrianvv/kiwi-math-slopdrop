import KiwiLean.R420.ExpectedInertiaRecurrence
import KiwiLean.R420.RawInertia

/-! The exact predicted pair of signed indices on one physical face ring. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature Module
set_option autoImplicit false
variable {W : Type*} [Fintype W] {d : ℕ}

def physicalHilbert (Δ : Complex W) (φ : Fin d→W→ℝ) (i : ℕ) : ℤ :=
  (finrank ℝ (Grade (linear Δ φ) i) : ℕ)

def correctIndices (Δ : Complex W) (φ : Fin d→W→ℝ) (tr : Canonical.Ring Δ φ→ₗ[ℝ] ℝ)
    (s : W→ℝ) (i r : ℕ) : Prop :=
  (pos (rawSigned Δ φ s tr i r) : ℤ)=expectedPositive (physicalHilbert Δ φ) i ∧
  (neg (rawSigned Δ φ s tr i r) : ℤ)=expectedNegative (physicalHilbert Δ φ) i

end KiwiLean.R420.Wall

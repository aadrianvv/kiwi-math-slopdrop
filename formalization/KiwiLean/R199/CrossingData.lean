import KiwiLean.R199.SignKernel
import KiwiLean.R199.LevelSigns

/-!
# Logarithmic coordinates for the first reciprocal-mass crossing
-/

namespace KiwiLean.R199.Crossing

open Finset Real
noncomputable section

def a := exp (-(1:ℝ)/2)
def b := 1+a
def scale (y t : ℝ) := exp (log y * t)

def initial (P : Finset ℕ) (X : ℝ) := P.filter (fun p : ℕ => (p:ℝ) ≤ X)

def I₁ (P : Finset ℕ) (X : ℝ) := 2*mass (initial P X)

def I₂ (P : Finset ℕ) (X : ℝ) :=
  4 * ∑ p ∈ P, (p:ℝ)⁻¹ * mass (initial P (X/p))

def I₃ (P : Finset ℕ) (X : ℝ) :=
  2 * ∑ p ∈ P, (p:ℝ)⁻¹ * I₂ P (X/p)

def tau (P : Finset ℕ) (y : ℝ) := I₁ P (scale y a)
def lam (P : Finset ℕ) (y : ℝ) := I₁ P (scale y (1-a))

end
end KiwiLean.R199.Crossing

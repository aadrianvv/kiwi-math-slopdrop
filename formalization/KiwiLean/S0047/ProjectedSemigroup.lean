import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! Projected three-alphabet highest weights, before identifying their multiplicities with
Specht multiplicities.  The mask is a projection on the two letter alphabets, not a
Borel-equivariance assumption. All polynomial substitutions and the flip are explicit. -/
namespace KiwiLean.S0047.PolynomialModel
noncomputable section
open MvPolynomial
open scoped BigOperators

abbrev Letter (d e : ℕ) := Fin d × Fin d × Fin e
abbrev Forms (d e : ℕ) := MvPolynomial (Letter d e) ℂ

def flip {d e : ℕ} : Forms d e →ₐ[ℂ] Forms d e :=
  rename (fun (t : Letter d e) => (t.2.1, t.1, t.2.2))

def letterProjection {d e : ℕ} (allowed : Fin d → Fin d → Bool) : Forms d e →ₐ[ℂ] Forms d e :=
  aeval fun t => if allowed t.1 t.2.1 then X t else 0

def diagonal {d e : ℕ} (a b : Fin d → ℂ) (c : Fin e → ℂ) : Forms d e →ₐ[ℂ] Forms d e :=
  aeval fun t => C (a t.1 * b t.2.1 * c t.2.2) * X t

def firstRaise {d e : ℕ} (i j : Fin d) (c : ℂ) : Forms d e →ₐ[ℂ] Forms d e :=
  aeval fun t => if t.1 = j then X t + C c * X (i,t.2.1,t.2.2) else X t

def secondRaise {d e : ℕ} (i j : Fin d) (c : ℂ) : Forms d e →ₐ[ℂ] Forms d e :=
  aeval fun t => if t.2.1 = j then X t + C c * X (t.1,i,t.2.2) else X t

def thirdRaise {d e : ℕ} (i j : Fin e) (c : ℂ) : Forms d e →ₐ[ℂ] Forms d e :=
  aeval fun t => if t.2.2 = j then X t + C c * X (t.1,t.2.1,i) else X t

def weight {s : ℕ} (lam' : Fin s → ℕ) (x : Fin s → ℂ) : ℂ := ∏ t, x t ^ lam' t

lemma weight_add {s : ℕ} (lam₁ lam₂ : Fin s → ℕ) (x : Fin s → ℂ) :
    weight (lam₁+lam₂) x = weight lam₁ x * weight lam₂ x := by
  simp only [weight, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The diagonal torus character together with the actual elementary upper unipotents. -/
structure Highest {d e : ℕ} (lam' : Fin d → ℕ) (μ : Fin e → ℕ) (P : Forms d e) : Prop where
  torus : ∀ a b c, diagonal a b c P = C (weight lam' a * weight lam' b * weight μ c) * P
  first : ∀ i j, i < j → ∀ c, firstRaise i j c P = P
  second : ∀ i j, i < j → ∀ c, secondRaise i j c P = P
  third : ∀ i j, i < j → ∀ c, thirdRaise i j c P = P

lemma Highest.mul {d e : ℕ} {lam₁ lam₂ : Fin d → ℕ} {μ₁ μ₂ : Fin e → ℕ}
    {P Q : Forms d e} (hP : Highest lam₁ μ₁ P) (hQ : Highest lam₂ μ₂ Q) :
    Highest (lam₁+lam₂) (μ₁+μ₂) (P*Q) where
  torus a b c := by
    rw [map_mul, hP.torus, hQ.torus, weight_add, weight_add, weight_add]
    simp only [map_mul]
    ring
  first i j h c := by rw [map_mul, hP.first i j h c, hQ.first i j h c]
  second i j h c := by rw [map_mul, hP.second i j h c, hQ.second i j h c]
  third i j h c := by rw [map_mul, hP.third i j h c, hQ.third i j h c]

/-- A highest-weight vector with specified flip and nonzero projection to allowed pair letters. -/
def Projects {d e : ℕ} (allowed : Fin d → Fin d → Bool) (lam' : Fin d → ℕ)
    (μ : Fin e → ℕ) (ε : ℂ) : Prop :=
  ∃ P : Forms d e, Highest lam' μ P ∧ flip P = C ε * P ∧ letterProjection allowed P ≠ 0

/-- This holds even for an arbitrary mask; to obtain an induced flip on the image,
the mask must be symmetric, as in the band application. -/
theorem projected_signed_semigroup {d e : ℕ} {allowed : Fin d → Fin d → Bool}
    {lam₁ lam₂ : Fin d → ℕ} {μ₁ μ₂ : Fin e → ℕ} {ε δ : ℂ}
    (hp : Projects allowed lam₁ μ₁ ε) (hq : Projects allowed lam₂ μ₂ δ) :
    Projects allowed (lam₁+lam₂) (μ₁+μ₂) (ε*δ) := by
  obtain ⟨P,hP,hF,hN⟩ := hp
  obtain ⟨Q,hQ,kF,kN⟩ := hq
  refine ⟨P*Q,hP.mul hQ,?_,?_⟩
  · rw [map_mul,hF,kF,map_mul]
    ring
  · rw [map_mul]
    exact mul_ne_zero hN kN

/-- Symmetry of the mask makes the coefficient-space flip descend through the actual projection. -/
theorem flip_projection {d e : ℕ} (allowed : Fin d → Fin d → Bool)
    (symm : ∀ i j, allowed i j = allowed j i) (P : Forms d e) :
    flip (letterProjection allowed P) = letterProjection allowed (flip P) := by
  have hh : (flip (d := d) (e := e)).comp (letterProjection allowed) =
      (letterProjection allowed).comp flip := by
    ext t
    rcases t with ⟨i,j,k⟩
    by_cases h : allowed i j = true
    · have h' : allowed j i = true := (symm i j).symm.trans h
      simp [flip, letterProjection, h, h']
    · have h' : allowed j i ≠ true := fun hh => h ((symm i j).trans hh)
      simp [flip, letterProjection, h, h']
  exact DFunLike.congr_fun hh P

#print axioms projected_signed_semigroup
#print axioms flip_projection
end
end KiwiLean.S0047.PolynomialModel

module

public import KiwiLean.P26a.OneDirection
public import KiwiLean.P26a.FaceNumbers

public section

/-!
# Reduction to the sum-of-variables case of anisotropy

The matrix in the remaining anisotropy hypothesis is over the base
field F, before either set of indeterminates is adjoined. Its direction
is the image of the sum of all the variables of the face ring. The
condition on the polynomial family in the earlier rigidity theorem is
derived by specialization. The second form is built in coordinates.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

open GradedPencil PencilBridge Module MvPolynomial RigidityMatrix

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {Δ : Complex V} {d : ℕ}

@[expose] noncomputable def homogeneous {L R T : Type*} [Field L] [CommRing R] [Algebra L R]
    {P : Pieces L R} (t : Basis T L P.T) (k : ℕ) : Submodule L R :=
  (homogeneousSubmodule T L k).map (aeval fun i => (t i : R)).toLinearMap

/-- Input data from the regular Artinian reduction and its base-field
pairing. The two middle and outer complementary dimensions are given by
duality. The degree-two products and the trace tensor have coefficients
in F. The only anisotropy test is on vectors over F. -/
structure SumReduction (Δ : Complex V) where
  F : Type u
  L : Type u
  R : Type u
  n : Type u
  T : Type u
  [fieldF : Field F]
  [charF : CharZero F]
  [fieldL : Field L]
  [charL : CharZero L]
  [ringR : CommRing R]
  [algR : Algebra L R]
  [finiteR : FiniteDimensional L R]
  [indexR : Fintype n]
  [indexT : Fintype T]
  [ne : Nonempty n]
  [algL : Algebra F L]
  [algP : Algebra (MvPolynomial (T ⊕ T) F) L]
  [frac : IsFractionRing (MvPolynomial (T ⊕ T) F) L]
  [tower : IsScalarTower F (MvPolynomial (T ⊕ T) F) L]
  θ : Fin 5 → V → L
  reg : Δ.Regular 5 θ
  P : Pieces L R
  Q : QuotientData Δ θ P
  t : Basis T L P.T
  r : Basis n L P.R
  deg : R →ₗ[L] L
  dim : finrank L P.R = finrank L P.S
  gen : Submodule.span L (Set.range (fun ij : T × T =>
    mul₁ P (t ij.1) (t ij.2))) = ⊤
  lower : ∀ k ≤ 4, ∀ b ∈ homogeneous t k, deg b = 0
  top : ∀ b ∈ homogeneous t 5, deg b = 0 → b = 0
  separate : ∀ x : P.T, (∀ b ∈ homogeneous t 4, deg ((x : R) * b) = 0) → x = 0
  outer : finrank L P.T = finrank L (homogeneous t 4)
  ell : ∀ i, t.equivFun P.ell i = algebraMap (MvPolynomial (T ⊕ T) F) L (X (.inl i))
  product : ∀ i j k, ∃ c : F, algebraMap F L c = r.repr (mul₁ P (t i) (t j)) k
  c : n → n → T → F
  trace : ∀ i j k, algebraMap F L (c i j k) = deg (((t k : R) * r i) * r j)
  a : T → F
  sum : ∀ i, algebraMap F L (a i) = t.equivFun (∑ v, Q.a v) i
  an : Specialization.Anisotropic (fun i j => ∑ k, a k * c i j k)

/-- Build the two-form data from the single pairing over F. -/
noncomputable def SumReduction.toReduction (D : SumReduction Δ) : ReductionData Δ := by
  classical
  obtain ⟨F, L, R, n, T, θ, reg, P, Q, t, r, deg, dim, gen, low, top, sep, outer,
    ell, prod, c, tr, a, _, an⟩ := D
  let B : Based n T P := ⟨t, r, deg, Specialization.one_direction t r deg c tr ell a an,
    dim, gen⟩
  let z := t.equivFun.symm (fun i => algebraMap (MvPolynomial (T ⊕ T) F) L (X (.inr i)))
  have g : B.Generic F z := by
    refine ⟨ell, ?_, prod, fun i j k => ⟨c j i k, tr j i k⟩⟩
    intro i
    change t.equivFun (t.equivFun.symm _) i = _
    rw [LinearEquiv.apply_symm_apply]
  exact ⟨F, L, R, n, T, θ, reg, P, Q, B, ⟨low, top, sep, outer⟩, z, g⟩

/-- The outstanding face-ring input with the sum-of-variables version
of anisotropy over the original parameter field. -/
@[expose] def SumInput : Prop :=
  ∀ {W : Type u} [DecidableEq W] [Fintype W] (Γ : Complex W),
    Complex.HomologySphere 5 Γ → Nonempty (SumReduction Γ)

theorem SumInput.faceRing (input : SumInput.{u}) : FaceRingInput.{u} :=
  fun Δ h => (input Δ h).map SumReduction.toReduction

theorem rigidity_of_sum (input : SumInput.{u}) (hd : 5 ≤ d)
    (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge (d+1) ∧ (d+1) * Fintype.card V - (d+2).choose 2 ≤ Δ.edgeCount ∧
      g₁ V d ≤ Δ.g₂ d :=
  ⟨rigidity input.faceRing hd h small, (rigidity_and_bound input.faceRing hd h small).2,
    g_number_bound input.faceRing hd h small⟩

#print axioms SumReduction.toReduction
#print axioms rigidity_of_sum

end KiwiLean.P26a.FaceRing

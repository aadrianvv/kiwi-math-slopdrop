module

public import KiwiLean.R402.FixedFlagAvoidance
public import KiwiLean.R402.FixedSurfaceCoordinateFlags
public import KiwiLean.R402.GraphBinaryRestriction

@[expose] public section

/-!
# R402 §5: the triangular coordinate change for the actual flag

In coordinates w₁ = X + a·u + a₂w₀ and w₀ = Y + z·u, the two
actual equations become the independent polynomial variables X,Y.
Both substitutions are explicit inverse algebra maps. They preserve
homogeneous grades, and dropping X,Y is exactly the original graph
restriction, not a new family of binary forms.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedFlagCoordinates

open MvPolynomial
open FixedFlagAvoidance FixedSurfaceCoordinateFlags GraphBinaryRestriction GrassmannianSquareZero
open R401.ApolarTrace

noncomputable section

variable {K : Type*} [Field K]

abbrev AmbientVars := Fin 2 ⊕ Fin 2

def planeForm (a : PlaneParameters K) : MvPolynomial AmbientVars K :=
  X (Sum.inr 1) - C (a 0) * X (Sum.inl 0) - C (a 1) * X (Sum.inl 1) - C (a 2) * X (Sum.inr 0)

def lineForm (z : LineParameters K) : MvPolynomial AmbientVars K :=
  X (Sum.inr 0) - C (z 0) * X (Sum.inl 0) - C (z 1) * X (Sum.inl 1)

def translateLine (z : LineParameters K) : MvPolynomial FlagVariables K :=
  X (some none) + C (z 0) * X (some (some 0)) + C (z 1) * X (some (some 1))

def translatePlane (a : PlaneParameters K) (z : LineParameters K) : MvPolynomial FlagVariables K :=
  X none + C (a 0) * X (some (some 0)) + C (a 1) * X (some (some 1)) + C (a 2) * translateLine z

def forwardVariable (a : PlaneParameters K) (z : LineParameters K) : AmbientVars → MvPolynomial FlagVariables K :=
  Sum.elim (fun i => X (some (some i))) (![translateLine z, translatePlane a z])

def backwardVariable (a : PlaneParameters K) (z : LineParameters K) : FlagVariables → MvPolynomial AmbientVars K
  | none => planeForm a
  | some none => lineForm z
  | some (some i) => X (Sum.inl i)

def flagForward (a : PlaneParameters K) (z : LineParameters K) :
    MvPolynomial AmbientVars K →ₐ[K] MvPolynomial FlagVariables K :=
  MvPolynomial.aeval (forwardVariable a z)

def flagBackward (a : PlaneParameters K) (z : LineParameters K) :
    MvPolynomial FlagVariables K →ₐ[K] MvPolynomial AmbientVars K :=
  MvPolynomial.aeval (backwardVariable a z)

theorem forward_backward (a : PlaneParameters K) (z : LineParameters K) :
    (flagForward a z).comp (flagBackward a z) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rcases i with _ | (_ | i)
  · simp [flagForward, flagBackward, forwardVariable, backwardVariable, planeForm, translatePlane]
    ring
  · simp [flagForward, flagBackward, forwardVariable, backwardVariable, lineForm, translateLine]
    ring
  · simp [flagForward, flagBackward, forwardVariable, backwardVariable]

theorem backward_forward (a : PlaneParameters K) (z : LineParameters K) :
    (flagBackward a z).comp (flagForward a z) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl i => simp [flagForward, flagBackward, forwardVariable, backwardVariable]
  | inr j =>
    fin_cases j
    · simp [flagForward, flagBackward, forwardVariable, backwardVariable, translateLine, lineForm]
      ring
    · simp [flagForward, flagBackward, forwardVariable, backwardVariable, translatePlane, translateLine,
        lineForm, planeForm]
      ring

/-- The actual four-variable coordinate isomorphism adapts to both members of the flag. -/
def flagEquiv (a : PlaneParameters K) (z : LineParameters K) :
    MvPolynomial AmbientVars K ≃ₐ[K] MvPolynomial FlagVariables K :=
  AlgEquiv.ofAlgHom (flagForward a z) (flagBackward a z) (forward_backward a z) (backward_forward a z)

@[simp] theorem flagEquiv_planeForm (a : PlaneParameters K) (z : LineParameters K) :
    flagEquiv a z (planeForm a) = X none := by
  have h := DFunLike.congr_fun (forward_backward a z) (MvPolynomial.X none : MvPolynomial FlagVariables K)
  change flagForward a z (planeForm a) = X none
  simpa [flagBackward, backwardVariable] using h

@[simp] theorem flagEquiv_lineForm (a : PlaneParameters K) (z : LineParameters K) :
    flagEquiv a z (lineForm z) = X (some none) := by
  have h := DFunLike.congr_fun (forward_backward a z) (MvPolynomial.X (some none) : MvPolynomial FlagVariables K)
  change flagForward a z (lineForm z) = X (some none)
  simpa [flagBackward, backwardVariable] using h

private theorem const_mul_linear {σ : Type*} (c : K) {f : MvPolynomial σ K}
    (fLinear : f.IsHomogeneous 1) : (C c * f).IsHomogeneous 1 := by
  simpa only [zero_add] using (isHomogeneous_C σ c).mul fLinear

theorem planeForm_linear (a : PlaneParameters K) : (planeForm a).IsHomogeneous 1 := by
  unfold planeForm
  exact (((isHomogeneous_X K _).sub (const_mul_linear _ (isHomogeneous_X K _))).sub
    (const_mul_linear _ (isHomogeneous_X K _))).sub (const_mul_linear _ (isHomogeneous_X K _))

theorem lineForm_linear (z : LineParameters K) : (lineForm z).IsHomogeneous 1 := by
  unfold lineForm
  exact ((isHomogeneous_X K _).sub (const_mul_linear _ (isHomogeneous_X K _))).sub
    (const_mul_linear _ (isHomogeneous_X K _))

theorem translateLine_linear (z : LineParameters K) : (translateLine z).IsHomogeneous 1 := by
  unfold translateLine
  exact ((isHomogeneous_X K _).add (const_mul_linear _ (isHomogeneous_X K _))).add
    (const_mul_linear _ (isHomogeneous_X K _))

theorem translatePlane_linear (a : PlaneParameters K) (z : LineParameters K) :
    (translatePlane a z).IsHomogeneous 1 := by
  unfold translatePlane
  exact (((isHomogeneous_X K _).add (const_mul_linear _ (isHomogeneous_X K _))).add
    (const_mul_linear _ (isHomogeneous_X K _))).add (const_mul_linear _ (translateLine_linear z))

theorem forwardVariable_linear (a : PlaneParameters K) (z : LineParameters K) (i : AmbientVars) :
    (forwardVariable a z i).IsHomogeneous 1 := by
  cases i with
  | inl i => exact isHomogeneous_X K _
  | inr j =>
    fin_cases j
    · exact translateLine_linear z
    · exact translatePlane_linear a z

theorem backwardVariable_linear (a : PlaneParameters K) (z : LineParameters K) (i : FlagVariables) :
    (backwardVariable a z i).IsHomogeneous 1 := by
  rcases i with _ | (_ | i)
  · exact planeForm_linear a
  · exact lineForm_linear z
  · exact isHomogeneous_X K _

theorem flagEquiv_grade {b : ℕ} (a : PlaneParameters K) (z : LineParameters K)
    {F : MvPolynomial AmbientVars K} (h : F.IsHomogeneous b) : (flagEquiv a z F).IsHomogeneous b := by
  change (MvPolynomial.aeval (forwardVariable a z) F).IsHomogeneous b
  simpa only [one_mul] using h.aeval (forwardVariable a z) (forwardVariable_linear a z)

theorem flagEquiv_symm_grade {b : ℕ} (a : PlaneParameters K) (z : LineParameters K)
    {F : MvPolynomial FlagVariables K} (h : F.IsHomogeneous b) : ((flagEquiv a z).symm F).IsHomogeneous b := by
  change (MvPolynomial.aeval (backwardVariable a z) F).IsHomogeneous b
  simpa only [one_mul] using h.aeval (backwardVariable a z) (backwardVariable_linear a z)

/-- The same ambient equation written in the flag coordinates. -/
def flagEquation {b : ℕ} (a : PlaneParameters K) (z : LineParameters K) (P : H AmbientVars K b) :
    H FlagVariables K b :=
  ⟨flagEquiv a z P.val, flagEquiv_grade a z P.property⟩

/-- Dropping the two flag variables is the literal original graph map. -/
theorem flagEquiv_binary (a : PlaneParameters K) (z : LineParameters K) (F : MvPolynomial AmbientVars K) :
    dropCoordinate (dropCoordinate (flagEquiv a z F)) = restrictToGraph (flagPoint a z) F := by
  have comp : (dropCoordinate.comp dropCoordinate).comp (flagForward a z) =
      restrictToGraph (flagPoint a z) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i => simp [flagForward, forwardVariable, restrictToGraph, graphVariable]
    | inr j =>
      fin_cases j
      · simp [flagForward, forwardVariable, restrictToGraph, graphVariable, translateLine,
          graphMatrix, flagPoint, Fin.sum_univ_two]
      · simp [flagForward, forwardVariable, restrictToGraph, graphVariable, translatePlane, translateLine,
          graphMatrix, flagPoint, planeLeft, Fin.sum_univ_two]
        ring
  exact DFunLike.congr_fun comp F

theorem binaryEquation_flagEquation {b : ℕ} (a : PlaneParameters K) (z : LineParameters K)
    (P : H AmbientVars K b) : binaryEquation (flagEquation a z P) = restrictDegree (flagPoint a z) b P :=
  Subtype.ext (flagEquiv_binary a z P.val)

end

end KiwiLean.R402.FixedFlagCoordinates

import KiwiLean.R189.MatchedBasisSplice
import KiwiLean.R189.PeelGramSchmidt

/-!
# The matched R189 Gram–Schmidt length list

The integer splice and the separate Euclidean residual identities now
give the literal list in PROOF.md:311 for an arbitrary supplied basis
of the actual intrinsic residual lattice.
-/

noncomputable section

open Set Module InnerProductSpace
open KiwiLean.R189.MatchedProjection KiwiLean.R189.IntrinsicProjection
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.MatchedZeroLayer
open KiwiLean.R189.MatchedBasisSplice KiwiLean.R189.PeelGramSchmidt
open scoped InnerProductSpace

namespace KiwiLean.R189.MatchedBasisGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram–Schmidt length of the real vector family underlying the actual
integer lattice basis. -/
def gsLength {n : ℕ} {L : Submodule ℤ E} (b : Basis (Fin n) ℤ L) (i : Fin n) : ℝ :=
  ‖gramSchmidt ℝ (fun j => (b j : E)) i‖

variable [FiniteDimensional ℝ E]

/-- Lift any residual basis and preserve its entire Gram–Schmidt list
between the leading length of v and the final reciprocal length of w. -/
theorem exists_basis_matched_gramSchmidt_lengths (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {v : L}
    (vNonzero : (v : E) ≠ 0) (vPrimitive : SaturatedLine L v)
    {w : integralDual (intrinsicProject L (v : E))} (wNonzero : w ≠ 0)
    (wPrimitive : SaturatedLine (integralDual (intrinsicProject L (v : E))) w) {n : ℕ}
    (b : Basis (Fin n) ℤ (intrinsicZeroLayer (intrinsicProject L (v : E))
      (w : realNormalPlane (v : E)))) :
    ∃ c : Basis (Fin ((n + 1) + 1)) ℤ L, c 0 = v ∧ gsLength c 0 = ‖(v : E)‖ ∧
      (∀ i : Fin n, gsLength c i.castSucc.succ = gsLength b i) ∧
      gsLength c (Fin.last n).succ = 1 / ‖(w : realNormalPlane (v : E))‖ := by
  obtain ⟨b', c, cFirst, cLifts, bEarly, bLast⟩ :=
    exists_basis_splice_matched L vNonzero vPrimitive wNonzero wPrimitive b
  let plane := realNormalPlane (v : E)
  let next := intrinsicProject L (v : E)
  let residualPlane := realNormalPlane (w : plane)
  let residual := intrinsicZeroLayer next (w : plane)
  let r : Fin n → residualPlane := fun i => (b i : residualPlane)
  let g : Fin (n + 1) → plane := fun i => (b' i : plane)
  let f : Fin ((n + 1) + 1) → E := fun i => (c i : E)
  have head : f 0 = (v : E) := congrArg (fun x : L => (x : E)) cFirst
  have lifts (i : Fin (n + 1)) : transverseToPlane (v : E) vNonzero (f i.succ) = g i :=
    congrArg (fun x : next => (x : plane)) (cLifts i)
  have early (i : Fin n) : g i.castSucc = (r i : plane) :=
    congrArg (fun x : next => (x : plane)) (bEarly i)
  have : DiscreteTopology next := intrinsicProject_discrete L v vNonzero
  have : IsZLattice ℝ next := intrinsicProject_isZLattice L v vNonzero
  have wAmbient : (w : plane) ≠ 0 := fun hz => wNonzero (Subtype.ext hz)
  have : DiscreteTopology residual := intrinsicZeroLayer_discrete next (w : plane)
  have : IsZLattice ℝ residual := intrinsicZeroLayer_isZLattice next w wAmbient
  have fullSpan : Submodule.span ℝ (Set.range r) = ⊤ := by
    let realBasis := b.ofZLatticeBasis ℝ residual
    have realCoe : (realBasis : Fin n → residualPlane) = r :=
      funext (b.ofZLatticeBasis_apply ℝ residual)
    simpa only [realCoe] using realBasis.span_eq
  refine ⟨c, cFirst, ?_, ?_, ?_⟩
  · change ‖gramSchmidt ℝ f 0‖ = _
    rw [show (0 : Fin ((n + 1) + 1)) = ⊥ from rfl, gramSchmidt_bot]
    exact congrArg norm head
  · intro i
    change ‖gramSchmidt ℝ f i.castSucc.succ‖ = ‖gramSchmidt ℝ r i‖
    rw [gramSchmidt_succ_transverse f vNonzero head g lifts, Submodule.norm_coe,
      gramSchmidt_castSucc_embedded g residualPlane r early, Submodule.norm_coe]
  · change ‖gramSchmidt ℝ f (Fin.last n).succ‖ = _
    rw [gramSchmidt_succ_transverse f vNonzero head g lifts, Submodule.norm_coe]
    exact norm_gramSchmidt_last_normal g wAmbient r early fullSpan bLast

end KiwiLean.R189.MatchedBasisGramSchmidt

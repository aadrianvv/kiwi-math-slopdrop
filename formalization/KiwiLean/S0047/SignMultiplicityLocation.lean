import KiwiLean.S0047.SignParity
import KiwiLean.S0047.ExteriorUniversality
import KiwiLean.S0047.SignOrbitTableau

/-! Exact sign location for every complex self-conjugate Specht, from the explicit
transverse tableau sign orbit. The exponent is half the number of off-diagonal cells. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private lemma column_specht_scalar {n : ℕ} {ν : YoungDiagram} (t : Tableau n ν)
    (hc : ν.rowLen 0=1) (g : Equiv.Perm (Fin n)) (x : Specht t) :
    spechtRep t g x = signC g • x := by
  classical
  have col (i : Fin n) : (t i).val.2=0 := by
    have H : (t i).val.2 < ν.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.zero_le _) le_rfl (t i).property)
    omega
  have base (h : Equiv.Perm (Fin n)) : wordRep n _ h (polytabloid t) = signC h • polytabloid t :=
    polytabloid_alternating t ⟨h,fun i => (col _).trans (col i).symm⟩
  have good (z : WordSpace n (ν.colLen 0)) (hx : z ∈ (spechtSub t).toSubmodule) :
      wordRep n _ g z = signC g • z := by
    change z ∈ Submodule.span ℂ (Set.range fun h : Equiv.Perm (Fin n) => wordRep n _ h (polytabloid t)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h,rfl⟩ := hy
      change wordRep n _ g (wordRep n _ h (polytabloid t)) = signC g • wordRep n _ h (polytabloid t)
      rw [←Module.End.mul_apply,←map_mul,base (g*h),base h,map_mul,smul_smul]
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add,smul_add] using congrArg₂ (·+·) hy hz
    | smul a y _ hy =>
      change wordRep n _ g (a • y) = signC g • (a • y)
      rw [map_smul,hy,smul_comm]
  exact Subtype.ext (good x.val x.property)

/-- Exactly one of the two physical signed squares contains the sign Specht; it is
symmetric exactly when `((n−durfee)/2)` is even. Each tested multiplicity is an actual
complex intertwining-space dimension, not an informal designation of the sign. -/
theorem self_conjugate_sign_location {n : ℕ} {μ ν : YoungDiagram} (hμ : μ.transpose=μ)
    (a : Tableau n μ) (t : Tableau n ν) (hc : ν.rowLen 0=1) :
    signedMultiplicity a t (signFlip μ) = 1 ∧ signedMultiplicity a t (!(signFlip μ)) = 0 := by
  classical
  obtain ⟨z,hz,hg,hf⟩ := self_conjugate_sign_vector hμ a
  rw [transposeLabels_sign hμ a] at hf
  let S := signedSquare (spechtRep a) (signFlip μ)
  let v : S.toSubmodule := ⟨z,Module.End.mem_eigenspace_iff.mpr hf⟩
  have hv (g) : S.toRepresentation g v = signC g • v := Subtype.ext (hg g)
  let L : Module.Dual ℂ (Specht t) := (LinearMap.proj (rowWord t)).comp (spechtSub t).toSubmodule.subtype
  let F : Representation.IntertwiningMap (spechtRep t) S.toRepresentation := {
    toLinearMap := L.smulRight v
    isIntertwining' := fun g => by
      apply LinearMap.ext; intro x
      change L (spechtRep t g x) • v = S.toRepresentation g (L x • v)
      rw [column_specht_scalar t hc,map_smul,map_smul,hv]
      simp only [smul_eq_mul,smul_smul,mul_comm] }
  have hF : F ≠ 0 := by
    intro he; apply hz
    let x : Specht t := ⟨polytabloid t,mem_cyclic _ _⟩
    have H := congrArg (fun T : Representation.IntertwiningMap (spechtRep t) S.toRepresentation => (T x).val) he
    change polytabloid t (rowWord t) • z = 0 at H
    simpa only [polytabloid_rowWord,one_smul] using H
  have hp := (signedMultiplicity_pos_iff a t (signFlip μ)).mpr ⟨F,hF⟩
  have h1 := sign_occurs_exactly_once a t hμ hc
  cases h : signFlip μ <;> simp only [h,Bool.not_false,Bool.not_true] at * <;> constructor <;> omega

#print axioms self_conjugate_sign_location
end
end KiwiLean.S0047

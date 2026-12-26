import KiwiLean.S0047.SplitAssociatorCharacter
import KiwiLean.S0047.SplitAssociatorSupport

/-! No chosen decomposition into irreducibles. Two commuting involutions
on the genuine tensor square give the four nonnegative multiplicities. -/
namespace KiwiLean.S0047.Assoc
open OAI.Saxl Equiv Equiv.Perm Module LinearMap
open scoped TensorProduct
noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Perm (Fin n)) V} (J : SignedInvolution ρ)

def flipInvol (ρ : Representation ℂ (Perm (Fin n)) V) : InvolutionOn (ρ.tprod ρ) where
  op:=(TensorProduct.comm ℂ V V).toLinearMap
  square _:=by simp
  commute g x:=by
    change TensorProduct.comm ℂ V V (TensorProduct.map (ρ g) (ρ g) x) = _
    rw [←TensorProduct.map_comm];rfl

def squareInvol : InvolutionOn (ρ.tprod ρ) where
  op:=TensorProduct.map J.op J.op
  square x:=by
    induction x using TensorProduct.inductionOn with
    | tmul u v=>simp [J.square]
    | add x y hx hy=>simp [hx,hy]
  commute g x:=by
    change TensorProduct.map J.op J.op (TensorProduct.map (ρ g) (ρ g) x) =
      TensorProduct.map (ρ g) (ρ g) (TensorProduct.map J.op J.op x)
    induction x using TensorProduct.inductionOn with
    | tmul u v=>
      simp only [TensorProduct.map_tmul,J.signed,TensorProduct.smul_tmul',TensorProduct.tmul_smul,
        smul_smul,signC_mul_self,one_smul]
    | add x y hx hy=>simp [hx,hy]

private theorem keeps_flip (b : Bool) (x) (hx : x∈((flipInvol ρ).eig b).toSubmodule) :
    (squareInvol J).op x∈((flipInvol ρ).eig b).toSubmodule := by
  change x∈Module.End.eigenspace _ _ at hx
  change _∈Module.End.eigenspace _ _
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  change TensorProduct.comm ℂ V V (TensorProduct.map J.op J.op x)=_
  rw [←TensorProduct.map_comm]
  change TensorProduct.map J.op J.op ((flipInvol ρ).op x)=_
  rw [hx,map_smul]
  rfl

def sectorInvol (b : Bool) : InvolutionOn ((flipInvol ρ).eig b).toRepresentation where
  op:=(squareInvol J).op.restrict (keeps_flip J b)
  square v:=Subtype.ext ((squareInvol J).square v.val)
  commute g v:=Subtype.ext ((squareInvol J).commute g v.val)

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem mixed_trace (g : Perm (Fin n)) :
    trace ℂ V ((J.op*ρ g).comp (J.op*ρ g)) = signC g * ρ.character (g^2) := by
  have E : (J.op*ρ g).comp (J.op*ρ g)=signC g • ρ (g^2) := by
    ext x
    change J.op (ρ g (J.op (ρ g x)))=signC g • ρ (g^2) x
    rw [J.signed,J.square,map_pow,pow_two];rfl
  rw [E,map_smul,smul_eq_mul,Representation.character]

/-- Every variable is a literal character of an ordinary finite-dimensional
representation, including the twined field on the prescribed source. -/
theorem square_on_flip (s : Bool) (g : Perm (Fin n)) :
    trace ℂ ((flipInvol ρ).eig s).toSubmodule
      ((sectorInvol J s).op*((flipInvol ρ).eig s).toRepresentation g) =
    (2:ℂ)⁻¹*((traceRead J g)^2 + flipSign ℂ s*signC g*ρ.character (g^2)) := by
  let F:=flipInvol ρ
  let S:=squareInvol J
  let U:=S.op.comp ((ρ.tprod ρ) g)
  have hU (x) (hx : x∈(F.eig s).toSubmodule) : U x∈(F.eig s).toSubmodule :=
    keeps_flip J s _ ((F.eig s).apply_mem_toSubmodule g hx)
  change trace ℂ (F.eig s).toSubmodule (U.restrict hU)=_
  rw [F.eig_trace s U hU]
  have G : U=TensorProduct.map (J.op*ρ g) (J.op*ρ g) := by
    change (TensorProduct.map J.op J.op).comp (TensorProduct.map (ρ g) (ρ g))=_
    exact (TensorProduct.map_comp ..).symm
  rw [G,trace_tensorProduct']
  change _=_
  rw [show (TensorProduct.map (J.op*ρ g) (J.op*ρ g)).comp F.op=
    (TensorProduct.map (J.op*ρ g) (J.op*ρ g)).comp (TensorProduct.comm ℂ V V).toLinearMap by rfl,
    tensor_flip_trace,mixed_trace]
  unfold traceRead
  ring

set_option backward.isDefEq.respectTransparency false in
theorem sector_character (s u : Bool) (g : Perm (Fin n)) :
    Representation.character (V:=((sectorInvol J s).eig u).toSubmodule)
      ((sectorInvol J s).eig u).toRepresentation g =
    (4:ℂ)⁻¹*((ρ.character g)^2 + flipSign ℂ s*ρ.character (g^2) +
      flipSign ℂ u*(traceRead J g)^2 +
      flipSign ℂ s*flipSign ℂ u*signC g*ρ.character (g^2)) := by
  rw [(sectorInvol J s).eig_character,square_on_flip]
  have e : ((flipInvol ρ).eig s).toRepresentation.character g =
    (2:ℂ)⁻¹*((ρ.character g)^2+flipSign ℂ s*ρ.character (g^2)) :=
    signedSquare_character ρ s g
  rw [e];ring

#print axioms square_on_flip
#print axioms sector_character
end
end KiwiLean.S0047.Assoc

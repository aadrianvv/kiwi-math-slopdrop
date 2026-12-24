import KiwiLean.S0047.EnlargedTwistedRow
import KiwiLean.S0047.SlonimCrossPair
import KiwiLean.S0047.ProjectedWordMask

/-! Twisting *both* factors is a genuine ordinary intertwiner, commuting with
the actual tensor flip. At a single admissible triangle word it evaluates
every genuine staircase tensor as a nonzero constant times the bilinear
pairing with the uncompressed cyclic generator. -/
namespace KiwiLean.S0047.BottomDetect
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct
variable {n:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]

def doubleTwist (ρ:Representation ℂ (Equiv.Perm (Fin n)) V) (J:ρ.Equiv (signTwist ρ)) :
    Representation.IntertwiningMap (ρ.tprod ρ) (ρ.tprod ρ) where
  toLinearMap:=TensorProduct.map J.toLinearEquiv.toLinearMap J.toLinearEquiv.toLinearMap
  isIntertwining' g:=by
    apply LinearMap.ext
    intro x;induction x using TensorProduct.inductionOn with
    | tmul v w=>
      have hv:=LinearMap.congr_fun (J.toIntertwiningMap.isIntertwining' g) v
      have hw:=LinearMap.congr_fun (J.toIntertwiningMap.isIntertwining' g) w
      change J (ρ g v)=signC g • ρ g (J v) at hv
      change J (ρ g w)=signC g • ρ g (J w) at hw
      change J (ρ g v) ⊗ₜ[ℂ] J (ρ g w)=ρ g (J v) ⊗ₜ[ℂ] ρ g (J w)
      rw [hv,hw,TensorProduct.smul_tmul_smul,signC_mul_self,one_smul]
    | add x y ih jh =>simp only [map_add,ih,jh]

def sectorTwist (ρ:Representation ℂ (Equiv.Perm (Fin n)) V) (J:ρ.Equiv (signTwist ρ)) (p:Bool) :
    Representation.IntertwiningMap (signedSquare ρ p).toRepresentation (signedSquare ρ p).toRepresentation where
  toLinearMap:=(((doubleTwist ρ J).toLinearMap.comp (signedSquare ρ p).toSubmodule.subtype).codRestrict _ (by
    intro x;apply Module.End.mem_eigenspace_iff.mpr
    change TensorProduct.comm ℂ V V (TensorProduct.map J.toLinearEquiv.toLinearMap J.toLinearEquiv.toLinearMap x.val) =
      flipSign ℂ p • (doubleTwist ρ J) x.val
    have E : TensorProduct.comm ℂ V V x.val = flipSign ℂ p • x.val := Module.End.mem_eigenspace_iff.mp x.property
    rw [←TensorProduct.map_comm, E, map_smul];rfl))
  isIntertwining' g:=by apply LinearMap.ext;intro x;apply Subtype.ext;exact LinearMap.congr_fun ((doubleTwist ρ J).isIntertwining' g) x.val

def admissibleWord (m:ℕ) := mergeWords (rowWord (stairTableau m)) (rowWord (stairRowTableau m))

theorem matching_coefficient (m:ℕ)
    (J:(spechtRep (stairTableau m)).Equiv (signTwist (spechtRep (stairTableau m)))) :
  ∃c:ℂ,c≠0 ∧ ∀z:Specht (stairTableau m)⊗[ℂ]Specht (stairTableau m),
    (spechtTensorMap (stairTableau m) (stairTableau m) (doubleTwist _ J z)) (admissibleWord m)=
    c*dotProduct (spechtTensorMap (stairTableau m) (stairTableau m) z) (staircaseWord m) :=by
  let a:=stairTableau m
  let b:=stairRowTableau m
  have E₁:∀g:columnGroup b,rowWord a ∘ g.val=rowWord a:=by
    intro g;funext i;apply Fin.ext;exact g.property i
  have E₂:∀g:columnGroup a,rowWord b ∘ g.val=rowWord b:=by
    intro g;funext i;apply Fin.ext;exact g.property i
  obtain ⟨c,hc,C⟩:=twisted_row_dot a b a J E₁
  obtain ⟨d,hd,D⟩:=twisted_row_dot a a b J E₂
  refine ⟨c*d,mul_ne_zero hc hd,fun z=>?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y=>
    change (spechtTensorMap a a (J x ⊗ₜ[ℂ] J y)) (admissibleWord m)=_
    have K (u v:Specht a):spechtTensorMap a a (u ⊗ₜ[ℂ] v)=wordTensor _ _ _ (u.val ⊗ₜ[ℂ] v.val):=by unfold spechtTensorMap;rfl
    rw [K,K,staircaseWord,Slonim.tensor_word_dot,wordTensor_tmul,admissibleWord,splitLeft_merge,splitRight_merge]
    change (J x).val (rowWord a)*(J y).val (rowWord b)=c*d*(dotProduct x.val (polytabloid b)*dotProduct y.val (polytabloid a))
    rw [C,D];ring
  | add x y ih jh =>
    rw [map_add,map_add,map_add,Pi.add_apply,ih,jh,add_dotProduct,mul_add]

#print axioms doubleTwist
#print axioms matching_coefficient
end
end KiwiLean.S0047.BottomDetect

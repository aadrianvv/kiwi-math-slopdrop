import KiwiLean.S0047.ProjectedContraction
/-! An arbitrary invariant linear test on the genuine signed word image
reduces to all polytabloid pairs, even for an arbitrary real or complex
compression. The conclusion is submodule membership, not merely detection. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private def symWords {n d:ℕ} (p:Bool):Module.End ℂ (WordSpace n (d*d)):=
  LinearMap.id+flipSign ℂ p • (pairFlip n d).toLinearMap

private theorem sym_pair {n:ℕ} {a:YoungDiagram} (p:Bool) (u v:Tableau n a):
    symWords p (rawPair u v)=signedPair p u v:=by
  change rawPair u v+flipSign ℂ p • pairFlip n _ (rawPair u v)=_
  rw [pairFlip_raw,signedPair]

private theorem sym_physical {n:ℕ} {a:YoungDiagram} (t:Tableau n a) (p:Bool)
    (z:(signedSquare (spechtRep t) p).toSubmodule):
    symWords p (spechtTensorMap t t z.val)=(2:ℂ) • spechtTensorMap t t z.val:=by
  have E:TensorProduct.comm ℂ _ _ z.val=flipSign ℂ p • z.val:=Module.End.mem_eigenspace_iff.mp z.property
  change spechtTensorMap t t z.val+flipSign ℂ p • pairFlip n _ (spechtTensorMap t t z.val)=_
  rw [pairFlip_spechtTensorMap,E,map_smul,smul_smul]
  cases p <;> simp [flipSign,two_smul]

theorem signed_image_induction {n d:ℕ} {a:YoungDiagram} (t:Tableau n a) (p:Bool)
    (A:Representation.IntertwiningMap (wordRep n (a.colLen 0*a.colLen 0)) (wordRep n d))
    {Z:Type*} [AddCommGroup Z] [Module ℂ Z] (B:WordSpace n d→ₗ[ℂ]Z) (U:Submodule ℂ Z)
    (gen:∀u v:Tableau n a,B (A (signedPair p u v))∈U)
    {w:WordSpace n d} (hw:w∈(compressedMap t p A).range): B w∈U:=by
  obtain ⟨z,rfl⟩:=hw
  let Q:=U.mkQ.comp (B.comp (A.toLinearMap.comp (symWords (n:=n) p)))
  have P:=spechtTensor_linear_ext t t Q (by
    intro u v
    change U.mkQ (B (A (symWords p (rawPair u v))))=0
    rw [sym_pair]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (gen u v)) z.val
  change U.mkQ (B (A (symWords p (spechtTensorMap t t z.val))))=0 at P
  rw [sym_physical t p z,map_smul,map_smul,map_smul] at P
  apply (Submodule.Quotient.mk_eq_zero U).mp
  exact (smul_eq_zero.mp P).resolve_left (by norm_num)
#print axioms signed_image_induction
end
end KiwiLean.S0047.Contraction

import KiwiLean.S0047.EnlargedFixedPair
import KiwiLean.S0047.EnlargedTwistedDetection
import KiwiLean.S0047.SlonimCrossPair
import KiwiLean.S0047.SignedContractionKernel
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The disjoint-allocation part of the one-factor-twisted flip test on the
actual square of every self-conjugate Specht module. The assertions concern
complex Hermitian coefficients of actual polytabloids, in one fixed copy of
the source, not a posited matrix supported on the Ferrers diagram. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct

variable {n : ℕ} {μ : YoungDiagram}
def atom (a s t : Tableau n μ) : Specht a⊗[ℂ]Specht a := pv a s ⊗ₜ[ℂ] pv a t

def mixed (a : Tableau n μ) (J : (spechtRep a).Equiv (signTwist (spechtRep a)))
    (x y : Specht a⊗[ℂ]Specht a) : ℂ :=
  dotProduct (spechtTensorMap a a (TensorProduct.comm ℂ _ _ (leftSignTwist (spechtRep a) J x)))
    (star (spechtTensorMap a a (leftSignTwist (spechtRep a) J y)))

private lemma star_word {n d e : ℕ} (u : WordSpace n d) (v : WordSpace n e) :
    star (wordTensor n d e (u ⊗ₜ[ℂ] v)) = wordTensor n d e (star u ⊗ₜ[ℂ] star v) :=by
  funext w;simp only [Pi.star_apply,wordTensor_tmul,star_mul];exact mul_comm _ _

private lemma tensor_word_tmul (a : Tableau n μ) (x y : Specht a) :
    spechtTensorMap a a (x ⊗ₜ[ℂ] y)=wordTensor _ _ _ (x.val ⊗ₜ[ℂ] y.val) :=by unfold spechtTensorMap;rfl

theorem mixed_atom (a s t u v : Tableau n μ)
    (J : (spechtRep a).Equiv (signTwist (spechtRep a))) :
    mixed a J (atom a s t) (atom a u v)=
    star (dotProduct (J (pv a u)).val (polytabloid t)) * dotProduct (J (pv a s)).val (polytabloid v) :=by
  simp only [mixed,atom,leftSignTwist,TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.comm_tmul,tensor_word_tmul]
  change dotProduct (wordTensor _ _ _ (polytabloid t ⊗ₜ[ℂ] (J (pv a s)).val))
    (star (wordTensor _ _ _ ((J (pv a u)).val ⊗ₜ[ℂ] polytabloid v)))=_
  rw [star_word,Slonim.tensor_word_dot,polytabloid_real,Matrix.dotProduct_star,polytabloid_real]

def Outside (a b : Tableau n μ) : Prop :=
  ∃ (x : Fin n) (k : ℕ), μ.colLen (a x).val.2≤k ∧ k≤(b x).val.2

theorem allocation_block_zero (self : μ.transpose=μ) (a s t u v : Tableau n μ)
    (J : (spechtRep a).Equiv (signTwist (spechtRep a)))
    (h : Outside s v ∨ Outside u t) : mixed a J (atom a s t) (atom a u v)=0 :=by
  rw [mixed_atom]
  rcases h with ⟨x,k,h1,h2⟩|⟨x,k,h1,h2⟩
  · rw [single_outside_zero self a s v J x k h1 h2,mul_zero]
  · rw [single_outside_zero self a u t J x k h1 h2,star_zero,zero_mul]

#print axioms single_outside_zero
#print axioms allocation_block_zero
end
end KiwiLean.S0047.Allocation

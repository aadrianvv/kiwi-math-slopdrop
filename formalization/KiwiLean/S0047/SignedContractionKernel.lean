import KiwiLean.S0047.TensorPolytabloidSpan
import KiwiLean.S0047.CyclicFlip
import KiwiLean.S0047.SignedSpecht
import OAI.RepresentationTheory.UniversalSquare.Contraction.PolynomialDetection

/-! A literal signed pair of polytabloid words. Functionals detecting it are
evaluated against the physical exchange of a source Specht with itself. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

def rawPair {n : ℕ} {α : YoungDiagram} (a b : Tableau n α) : WordSpace n (α.colLen 0 * α.colLen 0) :=
  wordTensor _ _ _ (polytabloid a ⊗ₜ[ℂ] polytabloid b)
def signedPair {n : ℕ} {α : YoungDiagram} (p : Bool) (a b : Tableau n α) : WordSpace n (α.colLen 0 * α.colLen 0) :=
  rawPair a b + flipSign ℂ p • rawPair b a

@[simp] theorem pairFlip_raw {n : ℕ} {α : YoungDiagram} (a b : Tableau n α) :
    pairFlip _ _ (rawPair a b) = rawPair b a := by
  simp only [rawPair,pairFlip_wordTensor,TensorProduct.comm_tmul]

theorem signedPair_real {n : ℕ} {α : YoungDiagram} (p : Bool) (a b : Tableau n α) :
    star (signedPair p a b) = signedPair p a b := by
  have H (s t : Tableau n α) : star (rawPair s t) = rawPair s t := polytabloidTensor_real s t
  cases p <;> simp [signedPair,flipSign,H]

theorem pairFlip_signedPair {n : ℕ} {α : YoungDiagram} (p : Bool) (a b : Tableau n α) :
    pairFlip _ _ (signedPair p a b) = flipSign ℂ p • signedPair p a b := by
  cases p <;> simp [signedPair,flipSign,add_comm]

theorem pairFlip_spechtTensorMap {n : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (z : Specht a ⊗[ℂ] Specht a) :
    pairFlip _ _ (spechtTensorMap a a z) = spechtTensorMap a a (TensorProduct.comm ℂ _ _ z) := by
  unfold spechtTensorMap
  change pairFlip _ _ (wordTensor _ _ _ (TensorProduct.map _ _ z)) =
    wordTensor _ _ _ (TensorProduct.map _ _ (TensorProduct.comm ℂ _ _ z))
  rw [pairFlip_wordTensor,TensorProduct.map_comm]

theorem word_flip_pairing {n d : ℕ} (x y : WordSpace n (d*d)) :
    dotProduct (pairFlip n d x) y = dotProduct x (pairFlip n d y) := by
  classical
  have sw : Function.Involutive (swapWord (n:=n) (d:=d)) := by intro w; simp [swapWord]
  let e : Equiv.Perm (Fin n → Fin (d*d)) := ⟨swapWord,swapWord,sw,sw⟩
  have H := Equiv.sum_comp e (fun w => x w * y (swapWord w))
  change (∑ w, x (swapWord w) * y (swapWord (swapWord w))) = ∑ w, x w * y (swapWord w) at H
  change (∑ w, x (swapWord w) * y w) = ∑ w, x w * y (swapWord w)
  have hs (w : Fin n → Fin (d*d)) : swapWord (swapWord w) = w := sw w
  simpa only [hs] using H

theorem signedPair_test {n : ℕ} {α : YoungDiagram} (p : Bool) (a b : Tableau n α)
    (x : WordSpace n (α.colLen 0 * α.colLen 0)) (hx : pairFlip _ _ x = flipSign ℂ p • x) :
    dotProduct x (signedPair p a b) = (2:ℂ) * dotProduct x (rawPair a b) := by
  have H := word_flip_pairing x (rawPair a b)
  rw [hx,pairFlip_raw,smul_dotProduct] at H
  rw [signedPair,dotProduct_add,dotProduct_smul,←H]
  cases p <;> simp [flipSign,smul_eq_mul] <;> ring

lemma signed_raw_range {n : ℕ} {α : YoungDiagram} (a u v : Tableau n α) (p : Bool) :
    signedPair p u v ∈ (spechtTensorMap a a).range := by
  let U : Specht a := ⟨polytabloid u,polytabloid_mem_all a u⟩
  let V : Specht a := ⟨polytabloid v,polytabloid_mem_all a v⟩
  refine ⟨U ⊗ₜ[ℂ] V + flipSign ℂ p • (V ⊗ₜ[ℂ] U),?_⟩
  rw [map_add,map_smul]
  unfold signedPair rawPair spechtTensorMap
  rfl

#print axioms pairFlip_spechtTensorMap
#print axioms signedPair_test
end
end KiwiLean.S0047.Contraction

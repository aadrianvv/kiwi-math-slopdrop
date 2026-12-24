import OAI.RepresentationTheory.Saxl.StaircaseTensor
import KiwiLean.S0047.FlipCharacter

/-! Exchange of the paired letters on the genuine cyclic staircase word. The transposition of
Ferrers cells interchanges the two chosen tableaux, so the cyclic orbit span is flip-stable.
The embedded Specht tensor square carries the actual flip, not a second unrelated involution. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

def swapWord {n d : ℕ} (w : Fin n → Fin (d*d)) : Fin n → Fin (d*d) :=
  mergeWords (splitRight w) (splitLeft w)

/-- Flip of the two coordinates of each paired letter, in the word coefficient representation. -/
def pairFlip (n d : ℕ) : Representation.IntertwiningMap (wordRep n (d*d)) (wordRep n (d*d)) where
  toLinearMap := { toFun := fun f w => f (swapWord w)
                   map_add' := by intros; rfl
                   map_smul' := by intros; rfl }
  isIntertwining' _ := by ext f w; rfl

lemma pairFlip_involutive (n d : ℕ) : Function.Involutive (pairFlip n d) := by
  intro x; funext w
  change x (swapWord (swapWord w)) = x w
  simp [swapWord]

lemma pairFlip_wordTensor {n d : ℕ} (z : WordSpace n d ⊗[ℂ] WordSpace n d) :
    pairFlip n d (wordTensor n d d z) =
      wordTensor n d d (TensorProduct.comm ℂ _ _ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    funext w
    change wordTensor n d d (x ⊗ₜ[ℂ] y) (swapWord w) = _
    simp [wordTensor_tmul, swapWord, mul_comm]

private lemma swap_tableau_moves (m : ℕ) : tableauMove (stairRowTableau m) (stairTableau m) =
    tableauMove (stairTableau m) (stairRowTableau m) := by
  ext i
  rfl

/-- The flip of the actual cyclic generator is a simultaneous position permutation of it. -/
theorem pairFlip_staircaseWord (m : ℕ) :
    pairFlip _ _ (staircaseWord m) =
      wordRep _ _ (tableauMove (stairTableau m) (stairRowTableau m)) (staircaseWord m) := by
  let s := stairTableau m
  let t := stairRowTableau m
  let g := tableauMove s t
  have h₁ : wordRep _ _ g (polytabloid s) = polytabloid t := (polytabloid_move s t).symm
  have h₂ : wordRep _ _ g (polytabloid t) = polytabloid s := by
    change wordRep _ _ (tableauMove (stairTableau m) (stairRowTableau m)) _ = _
    rw [← swap_tableau_moves, ← polytabloid_move]
  unfold staircaseWord
  rw [pairFlip_wordTensor, TensorProduct.comm_tmul, ← wordTensor_equivariant]
  change _ = wordTensor _ _ _
    (wordRep _ _ g (polytabloid t) ⊗ₜ[ℂ] wordRep _ _ g (polytabloid s))
  rw [h₁,h₂]

/-- The same orbit span is stable under flip for every staircase, with no restriction on `m`. -/
theorem pairFlip_mem_cyclic (m : ℕ) {x : WordSpace (staircase m).card ((staircase m).colLen 0 * (staircase m).colLen 0)}
    (hx : x ∈ staircaseCyclic m) : pairFlip _ _ x ∈ staircaseCyclic m := by
  change x ∈ Submodule.span ℂ _ at hx
  change pairFlip _ _ x ∈ (staircaseCyclic m).toSubmodule
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,rfl⟩ := hz
    rw [(pairFlip _ _).isIntertwining, pairFlip_staircaseWord]
    exact (staircaseCyclic m).apply_mem_toSubmodule g
      ((staircaseCyclic m).apply_mem_toSubmodule _ (mem_cyclic _ _))
  | zero => simpa only [map_zero] using (staircaseCyclic m).toSubmodule.zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (staircaseCyclic m).toSubmodule.add_mem hx hy
  | smul a x _ hx => simpa only [map_smul] using (staircaseCyclic m).toSubmodule.smul_mem a hx

/-- The genuine Specht-square embedding intertwines the physical tensor flip with the pair flip. -/
theorem pairFlip_staircaseTensorMap (m : ℕ)
    (z : Specht (stairTableau m) ⊗[ℂ] Specht (stairTableau m)) :
    pairFlip _ _ (staircaseTensorMap m z) = staircaseTensorMap m (TensorProduct.comm ℂ _ _ z) := by
  unfold staircaseTensorMap
  change pairFlip _ _ (wordTensor _ _ _ (TensorProduct.map _ _ z)) =
    wordTensor _ _ _ (TensorProduct.map _ _ (TensorProduct.comm ℂ _ _ z))
  rw [pairFlip_wordTensor, TensorProduct.map_comm]

#print axioms pairFlip_staircaseWord
#print axioms pairFlip_mem_cyclic
#print axioms pairFlip_staircaseTensorMap
end
end KiwiLean.S0047

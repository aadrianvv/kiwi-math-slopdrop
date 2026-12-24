import KiwiLean.S0047.FlipCompatibleCut
import OAI.RepresentationTheory.Saxl.BandSupport
/-! Flip on separated position products, the actual shifted staircase, and the trivial
one-row band used by the sign-preserving horizontal induction. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl
open scoped TensorProduct

lemma flip_positionProduct {n a b d : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b) (x : WordSpace a (d*d)) (y : WordSpace b (d*d)) :
    pairFlip n d (positionProduct e x y) = positionProduct e (pairFlip a d x) (pairFlip b d y) := rfl

lemma positionProduct_smul_left {n a b d : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b) (x : WordSpace a d) (y : WordSpace b d) (c : ℂ) :
    positionProduct e (c • x) y = c • positionProduct e x y := by
  funext w
  exact mul_assoc c (x (leftWord e w)) (y (rightWord e w))

lemma flip_lift {n d D : ℕ} (φ : Fin d → Fin D) (x : WordSpace n (d*d)) :
    pairFlip n D (pairLift φ x) = pairLift φ (pairFlip n d x) := by
  obtain ⟨z,rfl⟩ := (wordTensor n d d).surjective x
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add,hz,ht]
  | tmul z t => rw [pairLift_wordTensor,pairFlip_wordTensor,TensorProduct.comm_tmul,
      pairFlip_wordTensor,TensorProduct.comm_tmul,pairLift_wordTensor]

lemma one_color_flip {n d : ℕ} (P : Fin d → Prop) (hP : ∀ a b, P a → P b → a=b)
    (x y : WordSpace n d) (hx : x ∈ alphabetSub n d P) (hy : y ∈ alphabetSub n d P) :
    pairFlip n d (wordTensor n d d (x ⊗ₜ[ℂ] y)) = wordTensor n d d (x ⊗ₜ[ℂ] y) := by
  classical
  rw [pairFlip_wordTensor,TensorProduct.comm_tmul]
  funext w
  rw [wordTensor_tmul,wordTensor_tmul]
  let a := splitLeft w; let b := splitRight w
  change y a * x b = x a * y b
  by_cases ha : ∀ i, P (a i)
  · by_cases hb : ∀ i, P (b i)
    · have e : a=b := funext (fun i => hP _ _ (ha i) (hb i))
      rw [e,mul_comm]
    · push Not at hb
      rw [hx b hb,hy b hb,mul_zero,mul_zero]
  · push Not at ha
    rw [hx a ha,hy a ha,zero_mul,zero_mul]

lemma oneBand_flip (h : ℕ) : pairFlip _ _ (stairBandWord h 1) = stairBandWord h 1 := by
  apply one_color_flip (fun a => ¬1 ≤ a.val) _ _ _ (bandRowWord_alphabet h 1) (bandColumnWord_alphabet h 1)
  intro x y hx hy; apply Fin.ext; omega

lemma eigen_orbit {n d : ℕ} (p : Bool) (x : WordSpace n (d*d)) (hx : pairFlip n d x = flipSign ℂ p • x)
    (y : WordSpace n (d*d)) (hy : y ∈ cyclic (wordRep n (d*d)) x) :
    pairFlip n d y = flipSign ℂ p • y := by
  change y ∈ Submodule.span ℂ _ at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,rfl⟩ := hz
    exact (LinearMap.congr_fun ((pairFlip n d).isIntertwining' g) x).trans
      ((congrArg (wordRep n (d*d) g) hx).trans (map_smul _ _ _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,smul_add,hx,hy]
  | smul a x _ hx => rw [map_smul,hx,smul_comm]

#print axioms oneBand_flip
end
end KiwiLean.S0047.Cut

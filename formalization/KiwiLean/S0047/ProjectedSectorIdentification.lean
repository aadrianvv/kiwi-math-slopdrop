import KiwiLean.S0047.ProjectedPacketRealization

/-! A symmetric mask identifies the compressed ± sector with the actual flip
eigenspace inside the image of the entire square, including when the mask has kernel. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
open scoped TensorProduct

lemma pair_lift_flip {n d D : ℕ} (f : Fin d → Fin D) (x : WordSpace n (d*d)) :
    pairFlip n D (letterLift (pairLetterMap f f) x) =
      letterLift (pairLetterMap f f) (pairFlip n d x) := by
  obtain ⟨z,rfl⟩ := (wordTensor n d d).surjective x
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add,hz,ht]
  | tmul z t =>
    rw [letterLift_wordTensor,pairFlip_wordTensor,TensorProduct.comm_tmul,
      pairFlip_wordTensor,TensorProduct.comm_tmul,letterLift_wordTensor]

theorem maskAlphabet_flip {n d D : ℕ} (h : d ≤ D) (H : Fin (D*D) → Prop)
    (hH : ∀ a, H (swapLetter a) ↔ H a) (x : WordSpace n (d*d)) :
    pairFlip n D (maskAlphabet h H x) = maskAlphabet h H (pairFlip n d x) :=
  (wordMask_flip H hH _).trans (congrArg (wordMask H) (pair_lift_flip (Fin.castLE h) x))

theorem compressed_is_eigenspace {n D : ℕ} {α : YoungDiagram} (a : Tableau n α) (p : Bool)
    (h : α.colLen 0 ≤ D) (H : Fin (D*D) → Prop) (hH : ∀ j, H (swapLetter j) ↔ H j)
    (w : WordSpace n (D*D)) :
    w ∈ (compressedMap a p (maskAlphabet h H)).range ↔
      w ∈ ((maskAlphabet h H).comp (spechtTensorMap a a)).range ∧ pairFlip n D w = flipSign ℂ p • w := by
  let A := maskAlphabet (n:=n) h H
  let M := spechtTensorMap a a
  let F := TensorProduct.comm ℂ (Specht a) (Specht a)
  have he (z : Specht a ⊗[ℂ] Specht a) : pairFlip n D (A (M z)) = A (M (F z)) :=
    (maskAlphabet_flip h H hH _).trans (congrArg A (pairFlip_spechtTensorMap a z))
  constructor
  · rintro ⟨z,hz⟩
    change A (M z.val) = w at hz
    refine ⟨⟨z.val,hz⟩,?_⟩
    have hh : F z.val = flipSign ℂ p • z.val := Module.End.mem_eigenspace_iff.mp z.property
    rw [←hz,he,hh,map_smul,map_smul]
  · rintro ⟨⟨z,hz⟩,hw⟩
    change A (M z) = w at hz
    let y := (2:ℂ)⁻¹ • (z + flipSign ℂ p • F z)
    have hy : y ∈ (signedSquare (spechtRep a) p).toSubmodule := by
      apply Module.End.mem_eigenspace_iff.mpr
      cases p
      · simp [y,F,flipSign,add_comm]; module
      · simp [y,F,flipSign,add_comm]
    refine ⟨⟨y,hy⟩,?_⟩
    change A (M y) = w
    have hF : A (M (F z)) = flipSign ℂ p • w := (he z).symm.trans ((congrArg (pairFlip n D) hz).trans hw)
    change A (M ((2:ℂ)⁻¹ • (z + flipSign ℂ p • F z))) = w
    rw [map_smul,map_add,map_smul,map_smul,map_add,map_smul,hz,hF,smul_smul]
    cases p <;> simp [flipSign] <;> rw [←add_smul] <;> norm_num

#print axioms compressed_is_eigenspace
end
end KiwiLean.S0047.Contraction

import KiwiLean.S0047.EnlargedMarkedPhysical
/-! Part of the candidate-alphabet geometry from OpenAI's Universal Tensor Squares
(Support/CandidateSupport, Apache-2.0, adc7f1241b42e322a6451854ab7e4b4c146bf78a).
The second-layer support, identification of the physical high-letter map and
separation in both physical flip sectors are proved below. -/
namespace OAI.UniversalTensorSquare
open OAI.Saxl
noncomputable section
lemma candidateHighLetter_injective (M b δ : ℕ) (hM : 4 ≤ M) :
    Function.Injective (candidateHighLetter M b δ hM) := by
  intro a c hac
  have ha := a.isLt
  have hc := c.isLt
  simp only [staircase_colLen, Nat.sub_zero] at ha hc
  have he := congrArg Fin.val hac
  dsimp [candidateHighLetter] at he
  apply Fin.ext
  split_ifs at he <;> omega

lemma candidateHighLetter_marked (M b δ : ℕ) (hM : 4 ≤ M)
    (a : Fin ((staircase (M-2)).colLen 0)) :
    candidateMark M b (candidateHighLetter M b δ hM a).val := by
  have ha := a.isLt
  simp only [staircase_colLen, Nat.sub_zero] at ha
  dsimp [candidateMark, candidateHighLetter]
  split_ifs <;> omega

lemma candidateBandRow_alphabet {n M b δ : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) :
    candidateBandRow hM t ∈ alphabetSub _ _ (fun a => ¬ candidateMark M b a.val) := by
  apply altWord_mem_alphabet
  intro j
  have hn := candidateCutPositions_high t ((candidateCutPositions t).symm (Sum.inr j))
  simp only [Equiv.apply_symm_apply, Sum.isLeft_inr, Bool.false_eq_true, false_iff] at hn
  have hr := candidateRotateRow_mark M b δ hM (candidateBandTableau t j)
  have hh : ¬candidateMark M b (candidateRotateRow M b δ hM (candidateBandTableau t j)).val.2 :=
    fun hh => hn (hr.mp hh)
  simpa [rightWord, rowWord, transposeTableau, candidateRotateRowPositions, candidateBandTableau]
    using hh

lemma candidateBandCol_alphabet {n M b δ : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) :
    candidateBandCol hM t ∈ alphabetSub _ _ (fun a => ¬ candidateMark M b a.val) := by
  apply altWord_mem_alphabet
  intro j
  have hn := candidateCutPositions_high t ((candidateCutPositions t).symm (Sum.inr j))
  simp only [Equiv.apply_symm_apply, Sum.isLeft_inr, Bool.false_eq_true, false_iff] at hn
  have hr := candidateRotateCol_mark M b δ hM (candidateBandTableau t j)
  have hh : ¬candidateMark M b (candidateRotateCol M b δ hM (candidateBandTableau t j)).val.1 :=
    fun hh => hn (hr.mp hh)
  simpa [rightWord, rowWord, transposeTableau, candidateRotateColPositions, candidateBandTableau]
    using hh


end
end OAI.UniversalTensorSquare
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.UniversalTensorSquare Cut
open scoped TensorProduct

lemma align_letter_map {n a b d:ℕ} (h:b=d) (f:Fin a→Fin d) (x:WordSpace n (a*a)):
    align h (pairWordMap (letterLift (Fin.cast h.symm ∘ f)) (letterLift f) x)=pairLift f x:=by
  subst b
  obtain ⟨z,rfl⟩:=(wordTensor n a a).surjective x
  induction z using TensorProduct.inductionOn with
  | add z t hz ht=>simpa only [map_add,align] using congrArg₂ HAdd.hAdd hz ht
  | tmul z t=>simp only [pairWordMap_tensor,pairLift_wordTensor];rfl

theorem physical_high {M b δ:ℕ} (hm:4≤M):
    align (eqHeight M b δ) (candidateHighWord M b δ hm)=
        pairLift (candidateHighLetter M b δ hm) (staircaseWord (M-2)):=by
  exact align_letter_map (eqHeight M b δ) (candidateHighLetter M b δ hm) _

lemma cast_letter {n a b:ℕ} (h:a=b) (Q:ℕ→Prop) (x:WordSpace n a)
    (hx:x∈alphabetSub n a (fun i=>Q i.val)):
    (h ▸ x:WordSpace n b)∈alphabetSub n b (fun i=>Q i.val):=by
  subst a;exact hx

lemma align_word_pair {n a d:ℕ} (h:a=d) (x:WordSpace n a) (y:WordSpace n d):
    align h (wordTensor n a d (x ⊗ₜ[ℂ] y))=wordTensor n d d ((h ▸ x) ⊗ₜ[ℂ] y):=by
  subst a;rfl

def markLetter (M b d:ℕ) (z:Fin (d*d)) := candidateMark M b ((finProdFinEquiv.symm z).1).val

theorem high_letters {M b δ:ℕ} (hm:4≤M):
    align (eqHeight M b δ) (candidateHighWord M b δ hm)∈alphabetSub _ _ (markLetter M b _):=by
  rw [physical_high];unfold staircaseWord;rw [pairLift_wordTensor]
  apply pairWord_mem_alphabetLeft (fun i=>candidateMark M b i.val)
  apply letterLift_mem_alphabet
  exact candidateHighLetter_marked M b δ hm

theorem band_sector_letters {n M b δ:ℕ} (hm:4≤M) (t:Tableau n (candidate M b δ)) (q:Bool):
    sectorProj _ _ q (align (eqHeight M b δ) (candidateBandWord hm t)) ∈
      alphabetSub _ _ (fun z=>¬markLetter M b _ z):=by
  unfold candidateBandWord;rw [align_word_pair,sectorProj_apply]
  apply Submodule.add_mem
  · apply pairWord_mem_alphabetLeft (fun i=>¬candidateMark M b i.val)
    exact cast_letter (eqHeight M b δ) (fun j=>¬candidateMark M b j) _ (candidateBandRow_alphabet hm t)
  · apply Submodule.smul_mem;rw [pairFlip_wordTensor,TensorProduct.comm_tmul]
    apply pairWord_mem_alphabetLeft (fun i=>¬candidateMark M b i.val)
    exact candidateBandCol_alphabet hm t

#print axioms physical_high
#print axioms band_sector_letters
end
end KiwiLean.S0047.Marked

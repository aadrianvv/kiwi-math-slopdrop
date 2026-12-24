import KiwiLean.S0047.UnmaskedSignedSemigroup

/-! The restriction to pair letters of one-based sum minus one at most k
loses no sign of any two-row input for k≥3. Consequently an actual compressed
staircase constituent and an actual short ordinary constituent combine in
the projected bottom packet, without an unproved assertion about projection
of polynomial highest-weight vectors. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
open scoped TensorProduct

def bottomLetters (k D:ℕ) (u:Fin (D*D)) : Prop :=
  (finProdFinEquiv.symm u).1.val+(finProdFinEquiv.symm u).2.val+1≤k

theorem bottomLetters_flip (k D:ℕ) (u:Fin (D*D)) :
    bottomLetters k D (swapLetter u) ↔ bottomLetters k D u :=by
  simp only [bottomLetters,swapLetter,Equiv.symm_apply_apply];omega

lemma mask_injective_on_image {n d D:ℕ} (h:d≤D) (H:Fin (D*D)→Prop)
    (keep:∀i,H (pairLetterMap (Fin.castLE h) (Fin.castLE h) i)) :
    Function.Injective (maskAlphabet (n:=n) h H) :=by
  classical
  intro x y he;funext w
  let f:=pairLetterMap (Fin.castLE h) (Fin.castLE h)
  have inj:Function.Injective f:=pairLetterMap_injective _ _ (Fin.castLE_injective _) (Fin.castLE_injective _)
  have E:=congrFun he (f ∘ w)
  change coordinateProjection (fun w : Fin n→Fin (D*D) =>∀i,H (w i)) (letterLift f x) (f ∘ w)=
    coordinateProjection (fun w : Fin n→Fin (D*D) =>∀i,H (w i)) (letterLift f y) (f ∘ w) at E
  have K : ∀i,H ((f ∘ w) i) :=fun i=>keep (w i)
  simpa only [coordinateProjection_apply,ite_eq_left K,letterLift_eval f inj] using E

theorem bottom_short_injective {n d D k : ℕ} (h:d≤D) (lo:2*d≤k+1) :
    Function.Injective (maskAlphabet (n:=n) h (bottomLetters k D)) :=by
  apply mask_injective_on_image
  intro i;have h1:=(finProdFinEquiv.symm i).1.isLt;have h2:=(finProdFinEquiv.symm i).2.isLt
  simp only [bottomLetters,pairLetterMap,Equiv.symm_apply_apply,Fin.val_castLE];omega

/-- Two-row factors (d≤2, k≥3) are one instance. The stronger exact bound
holds for arbitrary source height d when k contains its full pair alphabet. -/
theorem compressed_short_product {n r D k:ℕ} (q:Bool) (rs ss us vs:List ℕ)
    (a:Tableau n (columnShape rs)) (b:Tableau r (columnShape ss))
    (t:Tableau n (columnShape us)) (s:Tableau r (columnShape vs))
    (ab:Tableau (n+r) (columnShape (rs++ss))) (ts:Tableau (n+r) (columnShape (us++vs)))
    (ha:(columnShape rs).colLen 0≤D) (hb:(columnShape ss).colLen 0≤D)
    (hab:(columnShape (rs++ss)).colLen 0≤D) (room:2*(columnShape ss).colLen 0≤k+1)
    (cyc:∀p,CompressedOccurrence a t p (maskAlphabet ha (bottomLetters k D)))
    (short:0<signedMultiplicity b s q) :
    ∀p,CompressedOccurrence ab ts p (maskAlphabet hab (bottomLetters k D)) :=by
  have small:=compressed_of_injective b s q _ (bottom_short_injective hb room) short
  intro p
  have H:=compressed_signed_semigroup (bottomLetters k D) (p==q) q rs ss us vs
    a b t s ab ts ha hb hab (cyc _) small
  cases p <;> cases q <;> exact H

#print axioms bottom_short_injective
#print axioms compressed_short_product
end
end KiwiLean.S0047.Contraction

import KiwiLean.S0047.EnlargedProjectedCyclic
import KiwiLean.S0047.SignedShapeSemigroup

/-! Shape-level version of the genuine compressed bottom packet. Source and
target tableaux are both arbitrary; no identification of ordinary and signed
support is used. Horizontal addition is performed *after* fixing the mask. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns KiwiLean.S0047.Contraction

def Masked {D:ℕ} (H:Fin (D*D)→Prop) (α μ:YoungDiagram) (p:Bool) : Prop :=
  α.card=μ.card ∧ ∃ h:α.colLen 0≤D, ∀ (n:ℕ) (a:Tableau n α) (t:Tableau n μ),
    CompressedOccurrence a t p (maskAlphabet h H)

lemma masked_same_target {n D:ℕ} {a b:YoungDiagram} (h:a.colLen 0≤D) (H:Fin (D*D)→Prop)
    (s:Tableau n a) (t t':Tableau n b) (p:Bool) :
    CompressedOccurrence s t p (maskAlphabet h H) ↔ CompressedOccurrence s t' p (maskAlphabet h H) :=by
  let V:=(compressedMap s p (maskAlphabet h H)).range
  let Occ (S:Subrepresentation (wordRep n (b.colLen 0))):=∃f:Representation.IntertwiningMap S.toRepresentation V.toRepresentation,f≠0
  change Occ (spechtSub t) ↔ Occ (spechtSub t')
  rw [spechtSub_tableau_independent t t']

theorem Masked.of_one {n D:ℕ} {a b:YoungDiagram} {h:a.colLen 0≤D} {H:Fin (D*D)→Prop} {p:Bool}
    (s:Tableau n a) (t:Tableau n b) (M:CompressedOccurrence s t p (maskAlphabet h H)) : Masked H a b p :=by
  have ha:a.card=n:=by simpa using (Fintype.card_congr s).symm
  have hb:b.card=n:=by simpa using (Fintype.card_congr t).symm
  refine ⟨ha.trans hb.symm,h,?_⟩
  intro l s' t';have : n=l:=ha.symm.trans (by simpa using (Fintype.card_congr s').symm)
  subst l
  apply (masked_same_target h H s' t t' p).mp
  apply (compressed_iff_contraction s' t p _ (maskAlphabet_star h H)).mpr
  exact (compressed_iff_contraction s t p _ (maskAlphabet_star h H)).mp M

private lemma masked_lists {rs ss us vs:List ℕ} {D:ℕ} {H:Fin (D*D)→Prop} {p q:Bool}
    (M:Masked H (columnShape rs) (columnShape us) p) (L:Masked H (columnShape ss) (columnShape vs) q)
    (fit:(columnShape (rs++ss)).colLen 0≤D) :
    Masked H (columnShape (rs++ss)) (columnShape (us++vs)) (p==q) :=by
  obtain ⟨ms,ha,P⟩:=M;obtain ⟨ls,hb,Q⟩:=L
  let k:=(columnShape rs).card;let l:=(columnShape ss).card
  have asz:(columnShape (rs++ss)).card=k+l:=by simp only [columnShape_card,List.sum_append,k,l]
  have tsz:(columnShape (us++vs)).card=k+l:=by
    change _ = (columnShape rs).card + (columnShape ss).card
    rw [ms,ls];simp only [columnShape_card,List.sum_append]
  let a:=canonicalTableau _ (rfl:(columnShape rs).card=k)
  let b:=canonicalTableau _ (rfl:(columnShape ss).card=l)
  let t:=canonicalTableau _ ms.symm;let s:=canonicalTableau _ ls.symm
  exact Masked.of_one (canonicalTableau _ asz) (canonicalTableau _ tsz)
    (compressed_signed_semigroup H p q rs ss us vs a b t s _ _ ha hb fit (P k a t) (Q l b s))

theorem Masked.horizontal {D:ℕ} {H:Fin (D*D)→Prop} {α β μ ν:YoungDiagram} {p q:Bool}
    (x:Masked H α μ p) (y:Masked H β ν q) (fit:(hAdd α β).colLen 0≤D) :
    Masked H (hAdd α β) (hAdd μ ν) (p==q):=by
  apply masked_lists _ _ fit
  · simpa only [original_columns] using x
  · simpa only [original_columns] using y

/-- All signed cyclic staircase constituents, combined with any genuine
two-row constituent, occur after the actual triangular pair-letter cutoff.
It is enough that k contains the staircase and the short square alphabet.
This form has no tableau-transport hypothesis and no target-height bound. -/
theorem enlarged_bottom_packet {m D k:ℕ} {τ σ ν:YoungDiagram}
    (h:(staircase m).colLen 0≤D) (hm:m≤k) (hs:σ.colLen 0≤D) (maskroom:2*σ.colLen 0≤k+1)
    (fit:(hAdd (staircase m) σ).colLen 0≤D) (t:Tableau (staircase m).card τ)
    (cyc:∀p,HasSignedCyclic t p) (S:SomeSign σ ν) :
    ∀p,Masked (bottomLetters k D) (hAdd (staircase m) σ) (hAdd τ ν) p :=by
  obtain ⟨q,sz,Q⟩:=S
  have small : Masked (bottomLetters k D) σ ν q := by
    refine ⟨sz,hs,?_⟩;intro n a v
    exact compressed_of_injective a v q _ (bottom_short_injective hs maskroom) (Q n a v)
  have st (p:Bool):Masked (bottomLetters k D) (staircase m) τ p:=
    Masked.of_one (stairTableau m) t (BottomDetect.compressed_cyclic h hm t p (cyc p))
  intro p
  have M:=(st (p==q)).horizontal small fit
  cases p <;> cases q <;> exact M

#print axioms Masked.horizontal
#print axioms enlarged_bottom_packet
end
end KiwiLean.S0047.Shape

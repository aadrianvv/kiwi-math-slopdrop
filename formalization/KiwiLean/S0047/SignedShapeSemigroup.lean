import KiwiLean.S0047.UnmaskedSignedSemigroup
/-! Tableau-independent horizontal/vertical semigroup, stated using actual
addition of Young row or column lengths. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
open KiwiLean.S0047.Contraction

def Occurs (α μ : YoungDiagram) (p : Bool) : Prop :=
  α.card = μ.card ∧ ∀ (n : ℕ) (a : Tableau n α) (t : Tableau n μ), 0 < signedMultiplicity a t p

def SomeSign (α μ : YoungDiagram) : Prop := ∃ p, Occurs α μ p
def Both (α μ : YoungDiagram) : Prop := ∀ p, Occurs α μ p

theorem eq_of_rows {α β : YoungDiagram} (h : ∀ i, α.rowLen i=β.rowLen i) : α=β := by
  apply SetLike.ext; rintro ⟨i,j⟩
  simp only [YoungDiagram.mem_iff_lt_rowLen,h]

lemma original_columns (α : YoungDiagram) : columnShape α.transpose.rowLens = α := by
  obtain ⟨e,hr,_⟩ := place_columns α (List.Perm.refl α.transpose.rowLens)
  exact eq_of_rows fun i => (columnShape_rowLen _ i).trans (placed_rowLen e hr i).symm

def hAdd (α β : YoungDiagram) : YoungDiagram := columnShape (α.transpose.rowLens++β.transpose.rowLens)
def vAdd (α β : YoungDiagram) : YoungDiagram := (hAdd α.transpose β.transpose).transpose

theorem hAdd_row (α β : YoungDiagram) (i : ℕ) : (hAdd α β).rowLen i = α.rowLen i+β.rowLen i := by
  change (columnShape _).rowLen i = _
  rw [columnShape_rowLen,List.countP_append,←columnShape_rowLen,←columnShape_rowLen,original_columns,original_columns]

theorem hAdd_card (α β : YoungDiagram) : (hAdd α β).card = α.card+β.card := by
  unfold hAdd
  rw [columnShape_card,List.sum_append,←columnShape_card,←columnShape_card,original_columns,original_columns]

theorem vAdd_col (α β : YoungDiagram) (j : ℕ) : (vAdd α β).colLen j = α.colLen j+β.colLen j := by
  simp only [vAdd,YoungDiagram.colLen_transpose,hAdd_row,YoungDiagram.rowLen_transpose]

theorem vAdd_card (α β : YoungDiagram) : (vAdd α β).card = α.card+β.card := by
  simp only [vAdd,YoungDiagram.card_transpose,hAdd_card]

theorem Occurs.from_one {n : ℕ} {α μ : YoungDiagram} {p : Bool} (a : Tableau n α) (t : Tableau n μ)
    (h : 0 < signedMultiplicity a t p) : Occurs α μ p := by
  have ha : α.card=n := by simpa using (Fintype.card_congr a).symm
  have ht : μ.card=n := by simpa using (Fintype.card_congr t).symm
  refine ⟨ha.trans ht.symm,?_⟩
  intro k b s
  have hb : n=k := ha.symm.trans (by simpa using (Fintype.card_congr b).symm)
  subst k
  rwa [←signedMultiplicity_shape rfl rfl a b t s p]

theorem Occurs.source_transpose {α μ : YoungDiagram} {p : Bool} (h : Occurs α μ p) : Occurs α.transpose μ p := by
  have H : Occurs α.transpose.transpose μ p := by simpa only [YoungDiagram.transpose_transpose] using h
  refine ⟨(YoungDiagram.card_transpose α).trans h.1,?_⟩
  intro n a t
  rw [signedMultiplicity_source_transpose]
  exact H.2 n (transposeTableau a) t

private theorem list_add {rs ss us vs : List ℕ} {p q : Bool}
    (h : Occurs (columnShape rs) (columnShape us) p) (h' : Occurs (columnShape ss) (columnShape vs) q) :
    Occurs (columnShape (rs++ss)) (columnShape (us++vs)) (p==q) := by
  let k := (columnShape rs).card; let l := (columnShape ss).card
  have ha : (columnShape (rs++ss)).card = k+l := by simp only [columnShape_card,List.sum_append,k,l]
  have ht : (columnShape (us++vs)).card = k+l := by
    change _ = (columnShape rs).card + (columnShape ss).card
    rw [h.1,h'.1]; simp only [columnShape_card,List.sum_append]
  let a := canonicalTableau _ (rfl : (columnShape rs).card=k)
  let b := canonicalTableau _ (rfl : (columnShape ss).card=l)
  let t := canonicalTableau _ h.1.symm; let s := canonicalTableau _ h'.1.symm
  exact Occurs.from_one (canonicalTableau _ ha) (canonicalTableau _ ht)
    (signed_semigroup p q rs ss us vs a b t s _ _ (h.2 k a t) (h'.2 l b s))

theorem Occurs.horizontal {α β μ ν : YoungDiagram} {p q : Bool} (x : Occurs α μ p) (y : Occurs β ν q) :
    Occurs (hAdd α β) (hAdd μ ν) (p==q) := by
  apply list_add
  · simpa only [original_columns] using x
  · simpa only [original_columns] using y

theorem Occurs.vertical {α β μ ν : YoungDiagram} {p q : Bool} (x : Occurs α μ p) (y : Occurs β ν q) :
    Occurs (vAdd α β) (hAdd μ ν) (p==q) := (x.source_transpose.horizontal y.source_transpose).source_transpose

theorem SomeSign.horizontal {α β μ ν : YoungDiagram} (x : SomeSign α μ) (y : SomeSign β ν) : SomeSign (hAdd α β) (hAdd μ ν) := by
  obtain ⟨p,hp⟩ := x; obtain ⟨q,hq⟩ := y; exact ⟨_,hp.horizontal hq⟩

theorem SomeSign.vertical {α β μ ν : YoungDiagram} (x : SomeSign α μ) (y : SomeSign β ν) : SomeSign (vAdd α β) (hAdd μ ν) := by
  obtain ⟨p,hp⟩ := x; obtain ⟨q,hq⟩ := y; exact ⟨_,hp.vertical hq⟩

theorem Both.vertical {α β μ ν : YoungDiagram} (x : Both α μ) (y : SomeSign β ν) : Both (vAdd α β) (hAdd μ ν) := by
  obtain ⟨q,hq⟩ := y; intro p
  let r := if q then p else !p
  have E : (r==q)=p := by cases q <;> cases p <;> rfl
  exact E ▸ @Occurs.vertical α β μ ν r q (x r) hq

theorem SomeSign.of_ordinary {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (h : 0 < kronecker a a t) : SomeSign α μ := by
  have E := signedMultiplicity_sum a t
  by_cases hp : 0 < signedMultiplicity a t true
  · exact ⟨true,Occurs.from_one a t hp⟩
  · exact ⟨false,Occurs.from_one a t (by omega)⟩

#print axioms Occurs.horizontal
#print axioms Occurs.vertical
end
end KiwiLean.S0047.Shape

import KiwiLean.S0047.EnlargedStaircase
import KiwiLean.S0047.TwoRowShapeGeometry
import KiwiLean.S0047.ExteriorUniversality

/-! A direct signed route to enlarged (not just triangular) degrees. The
staircase with two added arm packets is exactly one horizontal and one
vertical sum with a two-row shape and its transpose. Both signs therefore
survive after adding any two ordinary constituents of that small square.
In particular no upper bound on the height of the output is imposed. -/
namespace KiwiLean.S0047.Shape
open OAI.Saxl
noncomputable section

def armShape (b s:ℕ) := twoRow (2*b+s-1) b

lemma arm_row (b s i:ℕ) (hs:1≤s) : (armShape b s).rowLen i=
    if i=0 then b+s-1 else if i=1 then b else 0 := by
  rw [armShape,twoRow_row];split_ifs <;> omega

private def frontHeight (m b s j:ℕ) := if j<m-2 then m-j else
  if j<m-1+b then 2 else if j<m+b+s-1 then 1 else 0

lemma front_col (m b s j:ℕ) (hm:4≤m) (hs:1≤s) :
    (hAdd (staircase m) (armShape b s)).colLen j=frontHeight m b s j :=by
  apply col_via_rows;intro i
  rw [hAdd_row,arm_row _ _ _ hs,staircase_rowLen,frontHeight]
  split_ifs <;> omega

theorem arm_decomposition (m b s:ℕ) (hm:4≤m) (hs:1≤s) :
    vAdd (hAdd (staircase m) (armShape b s)) (armShape b s).transpose=enlarged m b s hm hs := by
  apply SetLike.ext;rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,vAdd_col,
    YoungDiagram.colLen_transpose,arm_row _ _ _ hs,front_col _ _ _ _ hm hs,enlarged_colLen,frontHeight,enlargedHeight]
  split_ifs <;> omega

lemma both_hadd_some {a b μ ν:YoungDiagram} (A:Both a μ) (B:SomeSign b ν) :
    Both (hAdd a b) (hAdd μ ν) :=by
  obtain ⟨q,hq⟩:=B;intro p;let z:=if q then p else !p
  have E:(z==q)=p:=by cases p <;> cases q <;> rfl
  exact E ▸ (A z).horizontal hq

theorem enlarged_arm_transfer {m b s:ℕ} (hm:4≤m) (hs:1≤s) {τ υ ν:YoungDiagram}
    (A:Both (staircase m) τ) (B:SomeSign (armShape b s) υ) (C:SomeSign (armShape b s) ν) :
    Both (enlarged m b s hm hs) (hAdd (hAdd τ υ) ν) :=by
  rw [←arm_decomposition]
  obtain ⟨p,hp⟩:=C
  exact (both_hadd_some A B).vertical ⟨p,hp.source_transpose⟩

lemma arm_trivial (b s:ℕ) (hs:1≤s) (positive:0<2*b+s-1) :
    SomeSign (armShape b s) (rect 1 (2*b+s-1)) :=by
  let a:=canonicalTableau (armShape b s) (show (armShape b s).card=2*b+s-1 from twoRow_card (by omega))
  let t:=canonicalTableau (rect 1 (2*b+s-1)) (show (rect 1 (2*b+s-1)).card=2*b+s-1 by rw [rect_card,one_mul])
  apply SomeSign.of_ordinary a t
  rw [trivial_square_multiplicity a t (by rw [rect_col];simp [positive])];decide

/-- Two uncontested rows of total size 2r can be attached to a genuinely
double triangular constituent in any positive enlargement. -/
theorem enlarged_padded_both {m b s:ℕ} (hm:4≤m) (hs:1≤s) (positive:0<2*b+s-1)
    {τ:YoungDiagram} (A:Both (staircase m) τ) :
    Both (enlarged m b s hm hs) (hAdd τ (rect 1 (2*(2*b+s-1)))) :=by
  have E:=enlarged_arm_transfer hm hs A (arm_trivial b s hs positive) (arm_trivial b s hs positive)
  have geom:hAdd (hAdd τ (rect 1 (2*b+s-1))) (rect 1 (2*b+s-1))=hAdd τ (rect 1 (2*(2*b+s-1))) :=by
    apply eq_of_rows;intro i
    simp only [hAdd_row,rect_row];split_ifs <;> omega
  rwa [geom] at E

#print axioms arm_decomposition
#print axioms enlarged_arm_transfer
#print axioms enlarged_padded_both
end
end KiwiLean.S0047.Shape

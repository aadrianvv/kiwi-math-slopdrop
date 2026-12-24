import KiwiLean.S0047.CriticalHookRestoreFactor
import KiwiLean.S0047.CriticalHookTrueBudget

/-! A genuinely new, isolated staircase box is in an unused row AND column.
The genuine complex skew-polytabloid orbit splits by the position carrying its
row colour. The position-stabilizer slice is therefore not a quotient in which
the induced copies could cancel. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

lemma old_avoids_box {m r:ℕ} (p:Level m r) {x z:Cell}
    (cx:x∈corners m∩p.val.cells) (hz:z∈deleted m p.val) :
    z.1≠x.1 ∧ z.2≠x.2 := by
  rcases x with ⟨i,j⟩; rcases z with ⟨a,b⟩
  have C:=mem_corners.mp (mem_inter.mp cx).1
  obtain ⟨zg,zn⟩:=mem_sdiff.mp hz
  have Z:=mem_staircase.mp zg
  have xp: (i,j)∈p.val := (mem_inter.mp cx).2
  constructor
  · intro eq
    change a = i at eq
    exact zn (p.val.up_left_mem (show a ≤ i by omega) (show b ≤ j by omega) xp)
  · intro eq
    change b = j at eq
    exact zn (p.val.up_left_mem (show a ≤ i by omega) (show b ≤ j by omega) xp)

theorem erased_unique_row_col {m r:ℕ} (p:Level m r) (q:Level m (r+1))
    (t:SkewTableau (r+1) (staircase m) q.val) (E:Link p q) :
    ∃i:Fin (r+1), (∀j,(t j).val.1=(t i).val.1 → j=i) ∧
                   (∀j,(t j).val.2=(t i).val.2 → j=i) := by
  obtain ⟨x,cx,eq⟩:=E
  have ed : deleted m q.val=insert x (deleted m p.val) := by
    rw [descend_uniq cx eq]
    exact deleted_erase p.property.1 (mem_inter.mp cx).1
  have hx : x∈deleted m q.val := ed ▸ mem_insert_self _ _
  let a : ↥((staircase m).cells \ q.val.cells) := ⟨x,hx⟩
  let i:=t.symm a
  have point : (t i).val=x := congrArg Subtype.val (t.apply_symm_apply a)
  have old (j:Fin (r+1)) (h:j≠i) : (t j).val∈deleted m p.val := by
    have mbr:(t j).val∈deleted m q.val := (t j).property
    rw [ed] at mbr
    apply (mem_insert.mp mbr).resolve_left
    intro e
    exact h (t.injective (Subtype.ext (e.trans point.symm)))
  refine ⟨i,?_,?_⟩
  · intro j E
    by_contra no
    rw [point] at E
    exact (old_avoids_box p cx (old j no)).1 E
  · intro j E
    by_contra no
    rw [point] at E
    exact (old_avoids_box p cx (old j no)).2 E

/-- All functions supported on row words in which precisely position i has colour c. -/
def positionSlice {n d:ℕ} (i:Fin n) (c:Fin d) : Submodule ℂ (WordSpace n d) where
  carrier:={f | ∀ w,¬(∀j,w j=c ↔ j=i) → f w=0}
  zero_mem':=by intro w h;rfl
  add_mem':=by intro f g hf hg w h;change f w+g w=0;rw [hf w h,hg w h,add_zero]
  smul_mem':=by intro z f hf w h;change z*f w=0;rw [hf w h,mul_zero]

lemma positionSlice_action {n d:ℕ} (g:Equiv.Perm (Fin n)) {i:Fin n} {c:Fin d}
    {f:WordSpace n d} (hf:f∈positionSlice i c) : wordRep n d g f∈positionSlice (g i) c := by
  intro w hw
  change f (w ∘ g)=0
  apply hf
  intro H
  apply hw
  intro j
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    (H (g.symm j)).trans (show (g.symm j=i) ↔ j=g i by
      constructor
      · intro e; exact (g.apply_symm_apply j).symm.trans (congrArg g e)
      · rintro rfl; exact g.symm_apply_apply _)

lemma isolated_poly_mem {r:ℕ} {θ μ:YoungDiagram} (t:SkewTableau r θ μ)
    (i:Fin r) (row:∀j,(t j).val.1=(t i).val.1 → j=i)
    (col:∀j,(t j).val.2=(t i).val.2 → j=i) :
    skewPolytabloid t∈positionSlice i (skewRow t i) := by
  classical
  let c:=skewRow t i
  have seed:(Pi.single (skewRow t) (1:ℂ):WordSpace r (θ.colLen 0))∈positionSlice i c := by
    intro w hw
    have ne:w≠skewRow t := by
      rintro rfl
      apply hw
      intro j
      constructor
      · intro h; exact row j (congrArg Fin.val h)
      · rintro rfl; rfl
    simp [ne]
  unfold skewPolytabloid
  apply Submodule.sum_mem
  intro g _
  apply Submodule.smul_mem
  have fixed:g.val i=i := col _ (g.property i)
  simpa only [fixed] using positionSlice_action g.val seed

def positionOrbit {n d:ℕ} (v:WordSpace n d) (i j:Fin n) : Submodule ℂ (WordSpace n d) :=
  Submodule.span ℂ {z | ∃g:Equiv.Perm (Fin n), g i=j ∧ z=wordRep n d g v}

lemma positionOrbit_le_slice {n d:ℕ} {v:WordSpace n d} {i j:Fin n} {c:Fin d}
    (hv:v∈positionSlice i c) : positionOrbit v i j≤positionSlice j c := by
  apply Submodule.span_le.mpr
  rintro z ⟨g,hg,rfl⟩
  change wordRep _ _ g v ∈ positionSlice j c
  rw [←hg]
  exact positionSlice_action g hv

theorem positionOrbit_iSup {n d:ℕ} (v:WordSpace n d) (i:Fin n) :
    (⨆j:Fin n,positionOrbit v i j)=(cyclic (wordRep n d) v).toSubmodule := by
  apply le_antisymm
  · apply iSup_le; intro j;apply Submodule.span_le.mpr
    rintro z ⟨g,hg,rfl⟩
    exact Submodule.subset_span ⟨g,rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨g,rfl⟩
    exact (le_iSup (fun j=>positionOrbit v i j) (g i)) (Submodule.subset_span ⟨g,rfl,rfl⟩)

theorem positionOrbit_sum_injective {n d:ℕ} {v:WordSpace n d} {i:Fin n} {c:Fin d}
    (hv:v∈positionSlice i c) (z:Fin n→WordSpace n d) (hz:∀j,z j∈positionOrbit v i j)
    (hs:(∑j,z j)=0) : ∀j,z j=0 := by
  intro j;funext w
  have S (k:Fin n):z k∈positionSlice k c:=positionOrbit_le_slice hv (hz k)
  by_cases h:∀a,w a=c ↔ a=j
  · have off (k:Fin n) (ne:k≠j):z k w=0 := by
      apply S k w
      intro H; exact ne ((H j).mp ((h j).mpr rfl)).symm
    have hh:=congrFun hs w
    rw [Finset.sum_apply,Finset.sum_eq_single j] at hh
    · exact hh
    · intro k _ hne;exact off k hne
    · simp
  · exact S j w h

#print axioms erased_unique_row_col
#print axioms isolated_poly_mem
#print axioms positionOrbit_iSup
#print axioms positionOrbit_sum_injective
end
end KiwiLean.S0047.CriticalHook

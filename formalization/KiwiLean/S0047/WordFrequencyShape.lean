import OAI.RepresentationTheory.UniversalSquare.Support.WordContents
import OAI.RepresentationTheory.Saxl.YoungRule
/-! An arbitrary finite word of positive length has a genuine sorted frequency
partition and a relabeling onto its rows. Unused word letters cause no assumptions. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

def freq {n d : ℕ} (w : Fin n → Fin d) (k : Fin d) :=
  (Finset.univ.filter fun i => w i=k).card

theorem word_frequency_shape {n d : ℕ} (w : Fin n → Fin d) (hn : 0<n) :
    ∃ (θ : YoungDiagram) (f : Fin d → Fin (θ.colLen 0)), θ.card=n ∧
      (∀ j, freq (f∘w) j = θ.rowLen j) ∧ (∀ j : Fin (θ.colLen 0), ∃ k, θ.rowLen j=freq w k) := by
  classical
  let S := Finset.univ.image w
  let index := Fintype.equivFin (↑S : Type _)
  let cs := List.ofFn (fun j => freq w (index.symm j).val)
  let θ := (columnShape cs).transpose
  have good (x : ↑S) : 0<freq w x.val := by
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp x.property
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have pos : ∀ c ∈ cs, 0<c := by
    intro c hc; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact good _
  obtain ⟨q,hq⟩ := list_get_equiv (columnShape_rows_permutation cs pos)
  let I : Fin (Fintype.card (↑S : Type _)) ≃ Fin cs.length := finCongr (by simp [cs])
  let J : Fin θ.rowLens.length ≃ Fin (θ.colLen 0) := finCongr θ.length_rowLens
  let E : (↑S : Type _) ≃ Fin (θ.colLen 0) := ((index.trans I).trans q).trans J
  have row (x : ↑S) : θ.rowLen (E x) = freq w x.val := by
    have H := hq (I (index x))
    change θ.rowLens.get (q (I (index x))) = cs.get (I (index x)) at H
    rw [List.get_eq_getElem,YoungDiagram.get_rowLens] at H
    calc θ.rowLen (E x) = θ.rowLen (q (I (index x))).val := rfl
         _ = cs.get (I (index x)) := H
         _ = _ := by simp [cs,I]
  have hw (i) : w i ∈ S := Finset.mem_image_of_mem w (Finset.mem_univ i)
  let first : ↑S := ⟨w ⟨0,hn⟩,hw _⟩
  let f (z : Fin d) := if h : z∈S then E ⟨z,h⟩ else E first
  have fe (i) : f (w i)=E ⟨w i,hw i⟩ := dite_eq_left (hw i)
  have he (j) : freq (f∘w) (E j) = freq w j.val := by
    unfold freq; congr 1; apply Finset.filter_congr; intro i _
    change f (w i)=E j ↔ w i=j.val
    rw [fe,E.injective.eq_iff,Subtype.ext_iff]
  have hrows (j : Fin (θ.colLen 0)) : freq (f∘w) j = θ.rowLen j := by
    obtain ⟨a,rfl⟩ := E.surjective j; exact (he a).trans (row a).symm
  refine ⟨θ,f,?_,hrows,?_⟩
  · have H := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin (θ.colLen 0))) (f∘w)
    change (∑ j, freq (f∘w) j) = _ at H
    simp at H
    rw [←rowPrefix_eq_card θ (le_refl _)]
    change (∑ i ∈ Finset.range (θ.colLen 0), θ.rowLen i) = n
    rw [←Fin.sum_univ_eq_sum_range]
    simpa only [hrows] using H
  · intro j
    obtain ⟨a,rfl⟩ := E.surjective j; exact ⟨a.val,row a⟩

#print axioms word_frequency_shape
end
end KiwiLean.S0047.Shape

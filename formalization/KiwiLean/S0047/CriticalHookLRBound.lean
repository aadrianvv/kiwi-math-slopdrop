import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord

/-! A true LR multiplicity is bounded by the degree of its content shape:
known positions of distinct rows allow recovery from the single ballot word,
which is the recording word of a unique ordinary standard tableau. -/
namespace KiwiLean.S0047.CriticalHook
open TauCeti
open scoped Classical
noncomputable section

lemma row_word_cut {ι α:Type*} (L:List ι) (f g:ι→List α)
    (lens:∀i,(f i).length=(g i).length)
    (e:L.flatMap f=L.flatMap g) : ∀i∈L,f i=g i := by
  induction L with
  | nil=>simp
  | cons a L ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at e
    obtain ⟨head,tail⟩:=List.append_inj e (lens a)
    intro i hi;rcases List.mem_cons.mp hi with rfl|hi
    · exact head
    · exact ih tail _ hi

lemma skew_reading_inj {p q:YoungDiagram} : Function.Injective
    (fun T:SkewSemistandardYoungTableau p q=>T.readingWord) := by
  intro T H E
  apply SkewSemistandardYoungTableau.eq_of_rowCount_eq;intro i j
  by_cases hi:i<q.colLen 0
  · have R:=row_word_cut (List.range (q.colLen 0)) T.rowReadingWord H.rowReadingWord
      (fun r=>by simp [SkewSemistandardYoungTableau.rowReadingWord_def]) E i (List.mem_range.mpr hi)
    rw [←T.count_rowReadingWord,←H.count_rowReadingWord,R]
  · rw [T.rowCount_eq_zero_of_colLen_le (by omega),H.rowCount_eq_zero_of_colLen_le (by omega)]

theorem lr_count_le_standard (p q b:YoungDiagram) : Nat.card (LRTableau p q b)≤standardCount b := by
  let E:=StandardYoungTableau.latticeWordEquiv b
  let F (t:LRTableau p q b) : {w:List ℕ // w.IsLatticeWord ∧ ∀i,w.count i=b.rowLen i} :=
    ⟨t.1.readingWord,t.2.2,fun i=>(t.1.count_readingWord i).trans (congrFun t.2.1 i)⟩
  have inj:Function.Injective F := by
    intro t v eq;apply Subtype.ext;apply skew_reading_inj
    exact congrArg Subtype.val eq
  rw [standardCount_def,←Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (E.symm ∘ F) (E.symm.injective.comp inj)

#print axioms lr_count_le_standard
end
end KiwiLean.S0047.CriticalHook

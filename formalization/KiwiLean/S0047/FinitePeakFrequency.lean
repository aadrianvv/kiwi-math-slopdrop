import KiwiLean.S0047.FiniteTriplePackets

/-! A refinement of the frequency-shape construction: record the
actual letter responsible for each positive row. The largest packet
can then be bounded separately from all other packets. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

theorem word_frequency_labelled {n d : ℕ} (w : Fin n → Fin d) (hn : 0<n) :
    ∃ (θ : YoungDiagram) (f : Fin d → Fin (θ.colLen 0)), θ.card=n ∧
      (∀ j, freq (f∘w) j = θ.rowLen j) ∧ (∀ j : Fin (θ.colLen 0), ∃ k, f k=j ∧ θ.rowLen j=freq w k) := by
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
    obtain ⟨a,rfl⟩ := E.surjective j; exact ⟨a.val,dite_eq_left a.property,row a⟩

theorem four_peak_ordinary (v : List ℕ) (positive : ∀ a ∈ v, 0 < a) (mass : 0 < v.sum)
    (peak : ℕ) (le : peak ≤ v.sum)
    (bound : ∀ a ∈ v, a*v.count a ≤ peak ∧ (a ≠ peak → 3*(a*v.count a)+peak ≤ v.sum+1))
    {μ : YoungDiagram} (height : μ.colLen 0 ≤ 4) (size : μ.card = v.sum)
    (width : peak ≤ μ.rowLen 0) : SomeSign (rowsShape v) μ := by
  let C := columnShape v
  let a := canonicalTableau C (columnShape_card v)
  let t := canonicalTableau μ size
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_labelled (columnLengthWord a) mass
  have cap (i : ℕ) (small : i < θ.colLen 0) :
      ∃ k, (f k).val = i ∧ θ.rowLen i ≤ peak ∧
        (k.val+1 ≠ peak → 3*θ.rowLen i+peak ≤ v.sum+1) := by
    obtain ⟨k,eq,hk⟩ := hF ⟨i,small⟩
    refine ⟨k,congrArg Fin.val eq,?_⟩
    change θ.rowLen i = _ at hk
    rw [hk,column_frequency]
    let s := k.val+1
    have E : v.count s = C.transpose.rowLens.count s :=
      (columnShape_rows_permutation v positive).count_eq s
    rw [←E]
    by_cases hv : s ∈ v
    · exact bound s hv
    · simp [List.count_eq_zero_of_not_mem hv]; omega
  have top : θ.rowLen 0 ≤ peak := by
    by_cases h : 0 < θ.colLen 0
    · obtain ⟨_,_,p,_⟩ := cap 0 h
      exact p
    rw [rowLen_zero_of_height_le θ (by omega)]; omega
  have second : 3*θ.rowLen 1+peak ≤ v.sum+1 := by
    by_cases h : 1 < θ.colLen 0
    · obtain ⟨k,eq,_,p⟩ := cap 1 h
      by_cases small : k.val+1 ≠ peak
      · exact p small
      obtain ⟨l,eq',_,q⟩ := cap 0 (by omega)
      have ne : l.val+1 ≠ peak := by
        intro he
        have E : k = l := Fin.ext (by omega)
        rw [E,eq'] at eq
        contradiction
      have := q ne
      have := θ.rowLen_anti 0 1 (by decide)
      omega
    rw [rowLen_zero_of_height_le θ (by omega)]; omega
  have hd : Dominates μ θ := by
    intro k
    by_cases high : 4 ≤ k
    · rw [rowPrefix_eq_card μ (by omega),size,←hθ]
      exact rowPrefix_le_card _ _
    have E := rowPrefix_eq_card μ height
    have H := μ.rowLen_anti 1 2 (by decide)
    have K := μ.rowLen_anti 2 3 (by decide)
    have L := θ.rowLen_anti 1 2 (by decide)
    interval_cases k <;> simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at E ⊢ <;> omega
  obtain ⟨p,hp⟩ := SomeSign.of_ordinary a t
    (kronecker_pos_of_column_content a t θ (size.trans hθ.symm) hd f hf)
  exact ⟨p,hp.source_transpose⟩

#print axioms four_peak_ordinary
end
end KiwiLean.S0047.Shape

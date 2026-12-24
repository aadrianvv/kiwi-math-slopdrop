import KiwiLean.S0047.WordFrequencyShape
import KiwiLean.S0047.TwoRowShapeGeometry
import OAI.RepresentationTheory.UniversalSquare.Specht.RepeatedColumns
/-! Compute the repeated-column packet sizes of an actual polytabloid, and use
the true column-content projection to supply every two-row target above that bound. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

theorem column_frequency {n : ℕ} {α : YoungDiagram} (a : Tableau n α) (k : Fin (α.colLen 0)) :
    freq (columnLengthWord a) k = (k.val+1)*α.transpose.rowLens.count (k.val+1) := by
  classical
  let J := finCongr α.transpose.length_rowLens
  let c := J.symm ∘ rowWord (transposeTableau a)
  let L := k.val+1
  let S := Finset.univ.filter (fun j : Fin α.transpose.rowLens.length => α.transpose.rowLens.get j=L)
  have hc (j) : freq c j = α.transpose.rowLens.get j := by
    have e (i) : c i=j ↔ rowWord (transposeTableau a) i = J j := J.symm_apply_eq
    change (Finset.univ.filter _).card = _
    simp only [e]
    rw [rowWord_content,List.get_eq_getElem,YoungDiagram.get_rowLens]; rfl
  have hw (i) : α.transpose.rowLens.get (c i)=L ↔ columnLengthWord a i=k := by
    rw [List.get_eq_getElem,YoungDiagram.get_rowLens,YoungDiagram.rowLen_transpose,Fin.ext_iff]
    change α.colLen (a i).val.2=k.val+1 ↔ α.colLen (a i).val.2-1=k.val
    have H : (a i).val.1 < α.colLen (a i).val.2 := YoungDiagram.mem_iff_lt_colLen.mp (a i).property
    constructor
    · intro he; rw [he]; omega
    · intro he; exact (Nat.sub_add_cancel (show 1≤α.colLen (a i).val.2 by omega)).symm.trans (congrArg (·+1) he)
  have H := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) S c
  have hr : (Finset.univ.filter (fun i => c i ∈ S)).card = freq (columnLengthWord a) k := by
    unfold freq; congr 1; apply Finset.filter_congr; intro i _; simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using hw i
  rw [hr] at H
  have hs : S.card = α.transpose.rowLens.count L := by
    simpa only [S,Fintype.card_subtype] using list_get_fiber_card α.transpose.rowLens L
  change (∑ j ∈ S, freq c j) = _ at H
  rw [←H]
  calc _ = ∑ _j ∈ S, L := Finset.sum_congr rfl fun j hj => (hc j).trans (Finset.mem_filter.mp hj).2
       _ = _ := by simp [hs,L,Nat.mul_comm]

theorem two_row_ordinary_of_packets {n : ℕ} (hn : 0<n) {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (h₂ : μ.colLen 0≤2) (hb : ∀ k : Fin (α.colLen 0), (k.val+1)*α.transpose.rowLens.count (k.val+1) ≤ μ.rowLen 0) :
    0 < kronecker a a t := by
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_shape (columnLengthWord a) hn
  have hμ : μ.card = n := by simpa using (Fintype.card_congr t).symm
  have hd : Dominates μ θ := by
    intro k; rcases k with _|k
    · simp [rowPrefix]
    rcases k with _|k
    · change rowPrefix θ 1 ≤ rowPrefix μ 1
      simp only [rowPrefix,Finset.sum_range_one]
      by_cases hp : 0<θ.colLen 0
      · obtain ⟨r,hr⟩ := hF ⟨0,hp⟩
        change θ.rowLen 0=_ at hr
        rw [hr,column_frequency]; exact hb r
      · rw [rowLen_zero_of_height_le θ (by omega)]; omega
    · rw [rowPrefix_eq_card μ (by omega),hμ,←hθ]
      exact rowPrefix_le_card _ _
  exact kronecker_pos_of_column_content a t θ (hμ.trans hθ.symm) hd f hf

#print axioms two_row_ordinary_of_packets
end
end KiwiLean.S0047.Shape

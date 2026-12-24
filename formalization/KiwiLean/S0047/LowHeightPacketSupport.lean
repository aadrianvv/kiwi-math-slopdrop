import KiwiLean.S0047.ColumnPacketFrequency
/-! All constituents with bounded height at once, from the literal word packet
projection. The single capacity test is independent of the output partition. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

theorem low_height_ordinary_of_packets {n : ℕ} (hn : 0<n) {d : ℕ} (hd : 0<d)
    {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ) (hr : μ.colLen 0≤d)
    (hb : ∀ k : Fin (α.colLen 0), d*((k.val+1)*α.transpose.rowLens.count (k.val+1)) ≤ n) :
    0 < kronecker a a t := by
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_shape (columnLengthWord a) hn
  have hμ : μ.card = n := by simpa using (Fintype.card_congr t).symm
  have row (i : ℕ) : d*θ.rowLen i≤n := by
    by_cases h : i<θ.colLen 0
    · obtain ⟨k,hk⟩ := hF ⟨i,h⟩
      change θ.rowLen i = _ at hk
      rw [hk,column_frequency]; exact hb k
    · rw [rowLen_zero_of_height_le _ (by omega),Nat.mul_zero]; omega
  have hD : Dominates μ θ := by
    intro q; by_cases hq : q ≤ d
    · have h := rowPrefix_mean μ hq
      rw [rowPrefix_eq_card μ hr,hμ] at h
      have hw : d*rowPrefix θ q ≤ q*n := by
        change d*(∑ i ∈ Finset.range q, θ.rowLen i) ≤ q*n
        rw [Finset.mul_sum]
        calc _ ≤ ∑ _i ∈ Finset.range q, n := Finset.sum_le_sum (fun i _ => row i)
             _ = _ := by simp
      exact Nat.le_of_mul_le_mul_left (hw.trans h) hd
    · rw [rowPrefix_eq_card μ (by omega),hμ,←hθ]; exact rowPrefix_le_card _ _
  exact kronecker_pos_of_column_content a t θ (hμ.trans hθ.symm) hD f hf

theorem low_height_signed_some {r d : ℕ} (hr : 0<r) (hd : 0<d) (cs : List ℕ)
    (hcs : ∀ e∈cs,0<e) (hc : (columnShape cs).card=r)
    (hb : ∀ e,0<e → d*(e*cs.count e)≤r) (μ : YoungDiagram) (hm : μ.card=r) (hμ : μ.colLen 0≤d) :
    SomeSign (columnShape cs).transpose μ := by
  let a := canonicalTableau _ hc; let t := canonicalTableau _ hm
  obtain ⟨p,hp⟩ := SomeSign.of_ordinary a t (low_height_ordinary_of_packets hr hd a t hμ (fun k => by
    rw [←(columnShape_rows_permutation cs hcs).count_eq]; exact hb _ (by omega)))
  exact ⟨p,hp.source_transpose⟩

#print axioms low_height_ordinary_of_packets
end
end KiwiLean.S0047.Shape

import KiwiLean.S0047.EnlargedAllOptimal
import KiwiLean.S0047.FiniteDonorShift

/-! The finite witness at 61 is the small-radius instance of the
enlarged staircase at index 10. The packet and band statements
apply directly at the actual radius, independently of the large-degree cutoff. -/
namespace KiwiLean.S0047.FiniteCore.SixtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Marked ColumnLR ShortTail YoungDiagram Shape
set_option maxHeartbeats 1500000

theorem source : finiteSource 51 = enlarged 10 (3/2) (1+3%2) (by decide) (by decide) := by
  let β := enlarged 10 (3/2) (1+3%2) (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 10 (3/2) (1+3%2) i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 12 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 51).rowLens = finiteSourceRows 51 := by
    change (ofRowLens (finiteSourceRows 51) _).rowLens = _
    rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 51, 0 < x)]
  change finiteSource 51 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 51).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 10 (3/2) (1+3%2) from funext col]
  rfl

theorem low {μ : YoungDiagram} (t : Tableau 61 μ) (height : 7 ≤ μ.colLen 0)
    (two : 2 ≤ μ.rowLen 0) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+10)
    (small : rowPrefix μ 4 ≤ 23) : Both (finiteSource 51) μ := by
  have size : μ.card = 61 := by simpa using (Fintype.card_congr t).symm
  have A : μ.card = (staircase 10).card+2*3 := by rw [staircase_card,size]
  have low : (μ.rowLens.take 4).sum ≤ 2*10+3 := by rw [sum_take_rows];exact small
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (5+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::μ.rowLen 2::μ.rowLen 3::μ.rowLen 4::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have pos : 0 < μ.rowLen 4 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 4 < μ.colLen 0))
  rw [source]
  by_cases narrow : μ.rowLen 0 ≤ 5
  · have budget := deep_narrow_budget (m:=10) (r:=3) (by decide) (by decide) (by decide)
      two narrow (by omega)
    exact both_of_deep_narrow_rows μ (_::_::_::l) (by decide) (by decide) budget A two narrow rows rfl
  have fit : μ.rowLen 0 ≤ 2*10-2 := by
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
    omega
  exact both_of_intermediate_four_rows μ (m:=10) (r:=3) ⟨le_rfl,by decide⟩
    (by decide) (by decide) (by decide) A low l rows (by omega) fit pos

attribute [local irreducible] signedMultiplicity in
theorem band_raw {n r : ℕ} {μ : YoungDiagram}
    (T : Tableau n (candidate 10 (r/2) (r%2))) (V : Tableau n μ) (B : TenWide.Flexible μ r) :
    Both (candidate 10 (r/2) (r%2)) μ := by
  have de : r%2 ≤ 1 := by omega
  have er : r = 2*(r/2)+r%2 := by omega
  obtain ⟨d,q,x,y,l,dp,du,qu,clear,orig,cross,room⟩ := B
  obtain ⟨s,e,ps,inc,ss,ee,base,extra,cap,full,away,ev,width,⟨F,Fr,Fc⟩,⟨G,Gr,Gc⟩⟩ :=
    band_subdiagram_columns _ 19 r d q dp cross clear room
  have size := ss.trans (candidateBandSize_eq (by decide : 4 ≤ 10) de er T).symm
  let a := canonicalTableau (ShortColumns.shape (r/2) (r%2))
    ((ShortColumns.card _ _ de).trans er.symm)
  have both := signed_of_regular_band (by decide : 4 ≤ 10) (BaseCert.all_regular_staircases 8 le_rfl)
    T x y l μ orig V s size inc
    (fun u => candidateBandWord_support_of_columns (by decide : 4 ≤ 10) de er du T a a ps
      base extra cap full away s e ee ev (width.trans qu) F Fr Fc G Gr Gc u)
  exact fun p => Occurs.from_one T V (both p)

attribute [local irreducible] signedMultiplicity enlarged finiteSource candidate in
theorem band {μ : YoungDiagram} (V : Tableau 61 μ) (B : TenWide.Flexible μ 3) :
    Both (finiteSource 51) μ := by
  have E : candidate 10 (3/2) (3%2) = finiteSource 51 :=
    (candidate_eq_enlarged 10 (3/2) (3%2) (by decide)).trans source.symm
  have A : (candidate 10 (3/2) (3%2)).card = 61 := by
    rw [E]
    exact finiteSource_card 51
  rw [←E]
  exact band_raw (r:=3) (canonicalTableau _ A) V B

#print axioms source
#print axioms low
#print axioms band
end
end KiwiLean.S0047.FiniteCore.SixtyOne

import KiwiLean.S0047.EnlargedTenSecondCorner
import KiwiLean.S0047.EnlargedMarkedRegularTransfer
import KiwiLean.S0047.EnlargedBandSrcBandBandGluing
import KiwiLean.S0047.EnlargedBandSrcBandBandCriterion
import KiwiLean.S0047.EnlargedBandSrcBandBandAllocationLists

/-! Any admissible position of the two reserves gives both physical
sectors at ten, assuming just the regular cyclic level at eight. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Marked

attribute [local irreducible] signedMultiplicity in
theorem signed_band {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (level : Cut.CyclicRegularLevel 8) {μ : YoungDiagram} (V : Tableau n μ)
    (B : Flexible μ (armRadius n)) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) V p := by
  let r := armRadius n
  have de : r%2 ≤ 1 := by omega
  have er : r = 2*(r/2)+r%2 := by omega
  have E : candidate 10 (r/2) (r%2) = largeDiagram n hn := by
    rw [candidate_eq_enlarged _ _ _ (by decide)]
    unfold largeDiagram
    congr 1 <;> omega
  let T : Tableau n (candidate 10 (r/2) (r%2)) := E.symm ▸ largeTableau n hn
  obtain ⟨d,q,x,y,l,dp,du,qu,clear,orig,cross,room⟩ := B
  obtain ⟨s,e,ps,inc,ss,ee,base,extra,cap,full,away,ev,width,⟨F,Fr,Fc⟩,⟨G,Gr,Gc⟩⟩ :=
    band_subdiagram_columns _ 19 r d q dp cross clear room
  have size := ss.trans (candidateBandSize_eq (by decide : 4 ≤ 10) de er T).symm
  let a := canonicalTableau (ShortColumns.shape (r/2) (r%2))
    ((ShortColumns.card _ _ de).trans er.symm)
  have both := signed_of_regular_band (by decide : 4 ≤ 10) level T x y l μ orig V s size inc
    (fun u => candidateBandWord_support_of_columns (by decide : 4 ≤ 10) de er du T a a ps
      base extra cap full away s e ee ev (width.trans qu) F Fr Fc G Gr Gc u)
  intro p
  rw [←signedMultiplicity_shape E rfl T (largeTableau n hn) V V p]
  exact both p

attribute [local irreducible] signedMultiplicity in
theorem signed_or_small {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (level : Cut.CyclicRegularLevel 8)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨
      Direct μ (armRadius n) ∨ Remainder μ (armRadius n) := by
  obtain B|D := ten_routes hn hm t H N high
  · exact Or.inl (signed_band hn hm level t B)
  · exact Or.inr D

#print axioms signed_band
#print axioms signed_or_small
end
end KiwiLean.S0047.TenWide

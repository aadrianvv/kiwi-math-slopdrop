import KiwiLean.S0047.EnlargedAdaptiveFourteenClassify
import KiwiLean.S0047.EnlargedAdaptiveSixPhysical
import KiwiLean.S0047.EnlargedAdaptiveTallReserve
import KiwiLean.S0047.EnlargedAdaptiveFourteenGeometry
import KiwiLean.S0047.EnlargedAdaptiveExclusion
import KiwiLean.S0047.EnlargedZeroActual
/-! All nonhook targets above the four-row large-sum threshold
at the exact index fourteen, without geometric or numerical assumptions
besides that threshold. Two independent crossing rows are used. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Marked

theorem fourteen_high_nonhooks (n:ℕ) (hn:65≤n) (hm:parityIndex n=14)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let r:=armRadius n
  by_cases z:r=0
  · have h:2<μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp H
    have w:1<μ.rowLen 1:=YoungDiagram.mem_iff_lt_rowLen.mp N
    have w':=μ.rowLen_anti 0 1 (by decide)
    have need:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨A,B⟩:=(large_zero_actual n hn z).double_required μ V need
    rintro (_|_) <;>assumption
  have rad:=index_radius_window hn;rw [hm] at rad
  have U:r≤23:=by have X:=rad.2 (by decide);omega
  obtain good|⟨d,dp,du,_,actual,prev⟩:=adaptive_high_restriction n hn μ V H N W
  · exact good
  rw [hm] at actual prev
  have first:d=1 ∨ rowPrefix μ (d-1)≤capFourteen false:=prev.imp id And.left
  obtain good|taller:=fourteen_classify false n hn hm dp du μ V H N (by omega) U actual first
  · exact good
  change decide (7≤μ.colLen (chosenDepth 14 d-1))=true at taller
  have height:=of_decide_eq_true taller
  have jge:2≤chosenDepth 14 d:=(fourteen_data false (by omega:0<r) U dp du).1
  have tall:7≤μ.colLen 1:=height.trans (μ.colLen_anti _ _ (by omega))
  have tall0:=tall.trans (μ.colLen_anti 0 1 (by decide))
  obtain ⟨e,ep,eu,cross,previous⟩:=crossing_at (by rw [hm] at W;omega:27≤rowPrefix μ 4)
  have D:=depth_ok (by decide:10≤14) ep eu
  obtain good|short:=adaptive_signed_or_short_prefix_tall n hn e (bandDepth 14 e) ep eu D.2.1
    (by simpa only [hm] using D.2.2) μ V H N (by omega) (by omega) (by simpa only [hm] using cross)
  · exact good
  have head:rowPrefix μ.transpose (chosenDepth 14 e)≤boundCols 14 r e:=by simpa only [sum_take_rows, boundCols, chosenDepth, bandDepth, r] using short
  obtain good|unique:=fourteen_classify true n hn hm ep eu μ V H N (by omega) U head previous
  · exact good
  change decide (e=3)=true at unique
  have ee:=of_decide_eq_true unique
  subst e
  have cut:rowPrefix μ 2≤26:=previous.resolve_left (by decide)
  have cols:rowPrefix μ.transpose 5≤2*r+23:=by
    change rowPrefix μ.transpose 5≤2*r+3+5*(3+1) at head
    omega
  have sz:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have eq:=index_decomposition hn;rw [hm] at eq
  have size:μ.card=105+2*r:=sz.trans eq
  obtain ⟨six,ten⟩:=fourteen_corner_dimensions μ U size cut cols
  exact signed_fourteen_tall_block n hn hm r rfl U μ V six ten

#print axioms fourteen_high_nonhooks
end
end KiwiLean.S0047.Adaptive

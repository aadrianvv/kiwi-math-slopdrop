import KiwiLean.S0047.EnlargedAdaptiveElevenClassify
import KiwiLean.S0047.EnlargedAdaptive76Physical
import KiwiLean.S0047.EnlargedAdaptiveExclusion
import KiwiLean.S0047.EnlargedZeroActual
/-! All nonhook targets above the four-row large-sum threshold
at the exact index eleven, without geometric or numerical assumptions
besides that threshold. Two independent crossing rows are used. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Marked

theorem eleven_high_nonhooks (n:ℕ) (hn:65≤n) (hm:parityIndex n=11)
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
  have U:r≤5:=by have X:=rad.1 (by decide);omega
  obtain good|⟨d,dp,du,_,actual,prev⟩:=adaptive_high_restriction n hn μ V H N W
  · exact good
  rw [hm] at actual prev
  have first:d=1 ∨ rowPrefix μ (d-1)≤capEleven false:=prev.imp id And.left
  obtain good|taller:=eleven_classify false n hn hm dp du μ V H N (by omega) U actual first
  · exact good
  change decide (7≤μ.colLen (chosenDepth 11 d-1))=true at taller
  have height:=of_decide_eq_true taller
  have jge:2≤chosenDepth 11 d:=(eleven_data false (by omega:0<r) U dp du).1
  have tall:7≤μ.colLen 1:=height.trans (μ.colLen_anti _ _ (by omega))
  have tall0:=tall.trans (μ.colLen_anti 0 1 (by decide))
  obtain ⟨e,ep,eu,cross,previous⟩:=crossing_at (by rw [hm] at W;omega:21≤rowPrefix μ 4)
  have D:=depth_ok (by decide:10≤11) ep eu
  obtain good|short:=adaptive_signed_or_short_prefix_tall n hn e (bandDepth 11 e) ep eu D.2.1
    (by simpa only [hm] using D.2.2) μ V H N (by omega) (by omega) (by simpa only [hm] using cross)
  · exact good
  have head:rowPrefix μ.transpose (chosenDepth 11 e)≤boundCols 11 r e:=by simpa only [sum_take_rows, boundCols, chosenDepth, bandDepth, r] using short
  obtain good|unique:=eleven_classify true n hn hm ep eu μ V H N (by omega) U head previous
  · exact good
  change decide (r=5 ∧ e=3 ∧ μ.colLen (chosenDepth 11 e-1)=8)=true at unique
  obtain ⟨R,ee,q⟩:=of_decide_eq_true unique
  subst e
  have q':μ.colLen 2=8:=q
  have h':rowPrefix μ.transpose 3≤25:=by rw [R] at head;exact head
  exact corner76_physical n hn hm R μ V cross h' q'

#print axioms eleven_high_nonhooks
end
end KiwiLean.S0047.Adaptive

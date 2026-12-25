import KiwiLean.S0047.EnlargedAdaptiveTwelveClassify
import KiwiLean.S0047.EnlargedAdaptiveTallReserve
import KiwiLean.S0047.EnlargedAdaptiveExclusion
import KiwiLean.S0047.EnlargedZeroActual
import KiwiLean.S0047.EnlargedDepthFourActual
/-! Genuine high-W4 signed occurrence at index twelve unless the actual
fourth column gives one of 38 pairs. All depth-four cases are discharged
by the true twisted split, not merely by comparing row sums. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Marked

theorem twelve_high_or_literal_corner (n:ℕ) (hn:65≤n) (hm:parityIndex n=12)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):
    (∀p,0<signedMultiplicity (largeTableau n hn) V p) ∨
      ((armRadius n,μ.colLen 3)∈twelveCritical ∧ rowPrefix μ 2≤22 ∧
        23≤rowPrefix μ 3 ∧ rowPrefix μ.transpose 4≤2*armRadius n+19):=by
  let r:=armRadius n
  by_cases z:r=0
  · left
    have h:2<μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp H
    have w:1<μ.rowLen 1:=YoungDiagram.mem_iff_lt_rowLen.mp N
    have w':=μ.rowLen_anti 0 1 (by decide)
    have need:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨A,B⟩:=(large_zero_actual n hn z).double_required μ V need
    rintro (_|_) <;>assumption
  have rad:=index_radius_window hn;rw [hm] at rad
  have U:r≤20:=by have X:=rad.2 (by decide);omega
  obtain good|⟨d,dp,du,_,actual,prev⟩:=adaptive_high_restriction n hn μ V H N W
  · exact Or.inl good
  rw [hm] at actual prev
  have first:d=1 ∨ rowPrefix μ (d-1)≤capTwelve false:=prev.imp id And.left
  obtain good|taller:=twelve_classify false n hn hm dp du μ V H N (by omega) U actual first
  · exact Or.inl good
  change decide (7≤μ.colLen (chosenDepth 12 d-1))=true at taller
  have height:=of_decide_eq_true taller
  have jge:2≤chosenDepth 12 d:=(twelve_data false (by omega:0<r) U dp du).1
  have tall:7≤μ.colLen 1:=height.trans (μ.colLen_anti _ _ (by omega))
  have tall0:=tall.trans (μ.colLen_anti 0 1 (by decide))
  obtain ⟨e,ep,eu,cross,previous⟩:=crossing_at (by rw [hm] at W;omega:23≤rowPrefix μ 4)
  have D:=depth_ok (by decide:10≤12) ep eu
  obtain good|short:=adaptive_signed_or_short_prefix_tall n hn e (bandDepth 12 e) ep eu D.2.1
    (by simpa only [hm] using D.2.2) μ V H N (by omega) (by omega) (by simpa only [hm] using cross)
  · exact Or.inl good
  have head:rowPrefix μ.transpose (chosenDepth 12 e)≤boundCols 12 r e:=by simpa only [sum_take_rows, boundCols, chosenDepth, bandDepth, r] using short
  obtain good|unique:=twelve_classify true n hn hm ep eu μ V H N (by omega) U head previous
  · exact Or.inl good
  change decide ((e=4 ∧ 14≤r) ∨ (e=3 ∧ (r,μ.colLen (chosenDepth 12 e-1))∈twelveCritical))=true at unique
  obtain ⟨eq4,_⟩|⟨eq3,core⟩:=of_decide_eq_true unique
  · subst e
    have U3:rowPrefix μ 3≤22:=previous.resolve_left (by decide)
    have h5:5≤μ.colLen 0:=by omega
    left
    apply all_large_depth_four_high n hn μ V (Or.inr hm) (by omega) h5
    · rw [sum_take_rows,hm];exact U3
    · rwa [sum_take_rows]
  · subst e
    have col:rowPrefix μ.transpose 4≤2*r+19:=by
      change rowPrefix μ.transpose 4≤2*r+3+4*(3+1) at head
      omega
    exact Or.inr ⟨core,previous.resolve_left (by decide),cross,col⟩

theorem twelve_small_radius_signed (n:ℕ) (hn:65≤n) (hm:parityIndex n=12) (ru:armRadius n≤10)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  obtain good|bad:=twelve_high_or_literal_corner n hn hm μ V H N W
  · exact good
  · have B:=critical_radius _ _ bad.1;omega
#print axioms twelve_high_or_literal_corner
#print axioms twelve_small_radius_signed
end
end KiwiLean.S0047.Adaptive

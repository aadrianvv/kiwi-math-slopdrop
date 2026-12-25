import KiwiLean.S0047.EnlargedAdaptiveTwelvePartial
import KiwiLean.S0047.EnlargedTwelveTileList
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
theorem twelve_high_remaining (n:ℕ) (hn:65≤n) (hm:parityIndex n=12) (μ:YoungDiagram)
    (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ) (W:2*parityIndex n+4≤rowPrefix μ 4):
    (∀p,0<signedMultiplicity (largeTableau n hn) V p) ∨
      ((armRadius n,μ.colLen 3)∈twelveNarrow ∧ rowPrefix μ 2≤22 ∧
        23≤rowPrefix μ 3 ∧ rowPrefix μ.transpose 4≤2*armRadius n+19):=by
  obtain left|⟨bad,P2,P3,P4⟩:=twelve_high_or_literal_corner n hn hm μ V H N W
  · exact Or.inl left
  obtain left|C:=signed_or_twelve_narrow n hn hm μ V bad P2 P4
  · exact Or.inl left
  · exact Or.inr ⟨C,P2,P3,P4⟩
theorem twelve_through_fifteen (n:ℕ) (hn:65≤n) (hm:parityIndex n=12) (R:armRadius n≤15)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  obtain left|b:=twelve_high_remaining n hn hm μ V H N W
  · exact left
  · have S:∀ p∈twelveNarrow,16≤p.1:=by decide +kernel
    have X:=S _ b.1;change 16≤armRadius n at X;omega
#print axioms twelve_high_remaining
#print axioms twelve_through_fifteen
end
end KiwiLean.S0047.Adaptive

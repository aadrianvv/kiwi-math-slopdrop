import KiwiLean.S0047.EnlargedAdaptiveChoice
import KiwiLean.S0047.EnlargedAdaptivePhysical
/-! Genuine high nonhook exclusions at every intermediate index.
The only parameter cases that can still fail the marked physical band
have the stated two-scalar numerical obstruction. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl

theorem adaptive_high_restriction (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (H:(2,0)∈μ) (N:(1,1)∈μ) (W:2*parityIndex n+4≤rowPrefix μ 4):
    let m:=parityIndex n;let r:=armRadius n
    (∀p,0<signedMultiplicity (largeTableau n hn) V p) ∨ ∃d:ℕ,
      let j:=bandDepth m d;let S:=2*r+3+j*(d+1)
      0<d ∧ d≤4 ∧ 2*m+4≤rowPrefix μ d ∧ rowPrefix μ.transpose j≤S ∧
        (d=1 ∨ rowPrefix μ (d-1)≤2*m+3 ∧ (n≤2*m+3+S ∨ (d-1)*j*n≤(2*m+3)*S)):=by
  let m:=parityIndex n;let r:=armRadius n
  obtain ⟨d,dp,du,cross,prev⟩:=crossing_index W
  let j:=bandDepth m d;let S:=2*r+3+j*(d+1)
  have D:=depth_ok (parityIndex_ge_ten hn) dp du
  obtain good|bad:=adaptive_signed_or_short_prefix n hn d j dp du D.2.1 D.2.2 μ V H N cross
  · exact Or.inl good
  · have col:rowPrefix μ.transpose j≤S:=by simpa only [sum_take_rows] using bad
    refine Or.inr ⟨d,dp,du,cross,col,?_⟩
    rcases prev with one|pr
    · exact Or.inl one
    · right;refine ⟨pr,?_⟩
      have A:μ.card=n:=by simpa using (Fintype.card_congr V).symm
      obtain left|right:=linked_prefix_area μ (d-1) j
      · have e:=left.trans (Nat.add_le_add pr col);rw [A] at e;exact Or.inl e
      · have e:=right.trans (Nat.mul_le_mul pr col);rw [A] at e;exact Or.inr e

theorem adaptive_high_double_when_excluded (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (H:(2,0)∈μ) (N:(1,1)∈μ) (d:ℕ) (dp:0<d) (du:d≤4)
    (W:2*parityIndex n+4≤rowPrefix μ d)
    (R:rowPrefix μ (d-1)≤2*parityIndex n+3)
    (exclude:let m:=parityIndex n;let j:=bandDepth m d;let S:=2*armRadius n+3+j*(d+1)
      2*m+3+S<n ∧ (2*m+3)*S<(d-1)*j*n):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let j:=bandDepth m d;let S:=2*armRadius n+3+j*(d+1)
  have D:=depth_ok (parityIndex_ge_ten hn) dp du
  obtain good|bad:=adaptive_signed_or_short_prefix n hn d j dp du D.2.1 D.2.2 μ V H N W
  · exact good
  · have col:rowPrefix μ.transpose j≤S:=by simpa only [sum_take_rows] using bad
    have size:μ.card=n:=by simpa using (Fintype.card_congr V).symm
    change 2*m+3+S<n ∧ (2*m+3)*S<(d-1)*j*n at exclude
    obtain A|B:=linked_prefix_area μ (d-1) j
    · have X:=A.trans (Nat.add_le_add R col);rw [size] at X;exact (not_lt_of_ge X exclude.1).elim
    · have X:=B.trans (Nat.mul_le_mul R col);rw [size] at X;exact (not_lt_of_ge X exclude.2).elim
#print axioms adaptive_high_double_when_excluded
end
end KiwiLean.S0047.Marked

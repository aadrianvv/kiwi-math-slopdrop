import KiwiLean.S0047.EnlargedTwistedSharpNarrow

/-! Exact narrow-width certificate for source indices 11 and 14, including
the exceptional radius 23 at width five. The first residual column is kept
literal and the remaining clipped mass uses the sharp integral bound. -/
namespace KiwiLean.S0047.ColumnLR
open OAI.Saxl ShortTail
open scoped BigOperators

def explicitSlimPalette (K m r:ℕ):List ℕ :=
  (if K=2 then [2*m-1+r] else [m+r/2-1,m+r/2+r%2])++Demand.middle 2 (m-4)

def sharpWidthCheck (m r K:ℕ):Bool :=
  decide (K*(r+2)≤triangle m+2*r) &&
    (List.range (K+1)).all fun t=>
      decide (exactCutBound (explicitSlimPalette K m r) t≤
        min t (K-(if K=2 then 2 else 3)) +
          Adaptive.concentrated K t (triangle m+r-3-(K-(if K=2 then 2 else 3))))

def sharpNarrowIndexCheck (m:ℕ):Bool :=
  (List.range (radiusLimit m+1)).all fun r=>
    (List.range 4).all fun k=>sharpWidthCheck m r (k+2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eleven_fourteen_width_certificate {m:ℕ}(hm:m=11∨m=14):
    sharpNarrowIndexCheck m=true:=by
  rcases hm with h|h <;> subst m <;> decide +kernel

theorem sharp_budget_of_check {m r K:ℕ}(H:sharpWidthCheck m r K=true):
    SharpSlimBudget m r K:=by
  have E:(staircase m).card=triangle m:=by rw [staircase_card];rfl
  unfold sharpWidthCheck at H
  obtain ⟨H1,H2⟩:=Bool.and_eq_true_iff.mp H
  refine ⟨?_,?_⟩
  · rw [E];exact of_decide_eq_true H1
  · intro t tk
    have :=List.all_eq_true.mp H2 t (List.mem_range.mpr (by omega))
    rw [E]
    exact of_decide_eq_true this

theorem eleven_fourteen_sharp_budget {m r K:ℕ}(hm:m=11∨m=14)
    (odd:m%2=1→2*r<m+1)(even:m%2=0→2*r<3*m+6)(two:2≤K)(five:K≤5):
    SharpSlimBudget m r K:=by
  have rad:r≤radiusLimit m:=by unfold radiusLimit;split <;> omega
  have H:=List.all_eq_true.mp (eleven_fourteen_width_certificate hm) r (List.mem_range.mpr (by omega))
  have J:=List.all_eq_true.mp H (K-2) (List.mem_range.mpr (by omega))
  rw [show K-2+2=K by omega] at J
  exact sharp_budget_of_check J

end KiwiLean.S0047.ColumnLR

namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem narrow_width_of_sharp_budget (n:ℕ) (hn:65≤n)
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5)
    (budget:SharpSlimBudget (parityIndex n) (armRadius n) (μ.rowLen 0)):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have hm10 := parityIndex_ge_ten hn
  have K:=sum_le_slot_bound 5 (μ.rowLens.take 4) fun x hx=>by
    obtain ⟨i,hi,h⟩:=List.mem_iff_getElem.mp (List.mem_of_mem_take hx)
    rw [YoungDiagram.get_rowLens] at h
    exact h ▸ ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans five)
  have length:=List.length_take_le 4 μ.rowLens
  have W:(μ.rowLens.take 4).sum≤2*parityIndex n+3:=by omega
  obtain ⟨R,A,h₂,h₃,q,q₅,l,rows,_⟩:=literal_intermediate_low_parameters hn hm10 μ V W
  by_cases zero:armRadius n=0
  · have height:5≤μ.colLen 0:=by
      rw [←YoungDiagram.length_rowLens,rows];simp
    have needed:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,a⟩:=(large_zero_actual n hn zero).double_required μ V needed
    rintro (_|_) <;>assumption
  · have H:=both_of_sharp_narrow_rows μ (h₃::q::q₅::l) hm10 (by omega:0<armRadius n)
      budget A two five rows rfl
    intro p
    exact (H p).2 _ (largeTableau n hn) V

theorem eleven_fourteen_full_narrow_width (n:ℕ) (hn:65≤n)
    (hm:parityIndex n=11∨parityIndex n=14)
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have bounds:=index_radius_window hn
  exact narrow_width_of_sharp_budget n hn μ V two five
    (eleven_fourteen_sharp_budget hm bounds.1 bounds.2 two five)

#print axioms eleven_fourteen_width_certificate
#print axioms eleven_fourteen_full_narrow_width
end
end KiwiLean.S0047

import KiwiLean.S0047.EnlargedTwistedDeepNarrow
import KiwiLean.S0047.EnlargedTwistedSharpNarrowActual
namespace KiwiLean.S0047.ColumnLR
open OAI.Saxl ShortTail

def deepWidthCheck (m r K:ℕ):Bool :=
  let A:=triangle m+r-3
  let f:=K-(if K=2 then 2 else 3)
  let b:=if K=2 then 1 else 0
  decide (K*(r+2)≤triangle m+2*r) &&
    (List.range (K+1)).all fun t=>
      decide (exactCutBound (explicitSlimPalette K m r) t≤
        min t f+min t (K-b)+r*min t (K-1)+
          Adaptive.concentrated K t (A-f-(K-b)-r*(K-1))) &&
      (List.range K).all fun j=>
        let y:=j+1
        decide (exactCutBound (explicitSlimPalette K m r) t≤
          min t f+min t (y-b)+Adaptive.concentrated (K-1) (min t (K-1)) (A-f-(y-b)))

def deepNarrowIndexCheck (m:ℕ):Bool :=
  (List.range (radiusLimit m+1)).all fun r=>
    (List.range 4).all fun k=>
      if m=10 ∧ k=3 ∧ 15≤r then true else deepWidthCheck m r (k+2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem deep_width_certificate {m:ℕ}(hm:m=10∨m=11∨m=12∨m=14):
    deepNarrowIndexCheck m=true:=by
  rcases hm with h|h|h|h <;> subst m <;> decide +kernel

theorem deep_budget_of_check {m r K:ℕ}(H:deepWidthCheck m r K=true):
    DeepSlimBudget m r K:=by
  have E:(staircase m).card=triangle m:=by rw [staircase_card];rfl
  unfold deepWidthCheck at H
  obtain ⟨H1,H2⟩:=Bool.and_eq_true_iff.mp H
  refine ⟨?_,?_,?_⟩
  · rw [E];exact of_decide_eq_true H1
  · intro t tk
    have J:=List.all_eq_true.mp H2 t (List.mem_range.mpr (by omega))
    rw [E]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp J).1
  · intro t y tk yp yk
    have J:=List.all_eq_true.mp H2 t (List.mem_range.mpr (by omega))
    have L:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp J).2 (y-1) (List.mem_range.mpr (by omega))
    change decide (_≤min t _+min t (y-1+1-_) + _)=true at L
    rw [show y-1+1=y by omega] at L
    rw [E]
    exact of_decide_eq_true L

theorem deep_narrow_budget {m r K:ℕ}(hm:m=10∨m=11∨m=12∨m=14)
    (odd:m%2=1→2*r<m+1)(even:m%2=0→2*r<3*m+6)(two:2≤K)(five:K≤5)
    (known:¬(m=10∧K=5∧15≤r)):
    DeepSlimBudget m r K:=by
  have rad:r≤radiusLimit m:=by unfold radiusLimit;split <;> omega
  have H:=List.all_eq_true.mp (deep_width_certificate hm) r (List.mem_range.mpr (by omega))
  have J:=List.all_eq_true.mp H (K-2) (List.mem_range.mpr (by omega))
  have n:¬(m=10∧K-2=3∧15≤r):=by intro ⟨a,b,c⟩;exact known ⟨a,by omega,c⟩
  rw [ite_eq_right n,show K-2+2=K by omega] at J
  exact deep_budget_of_check J

end KiwiLean.S0047.ColumnLR
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem deep_narrow_width (n:ℕ) (hn:65≤n)
    (hm:parityIndex n=10∨parityIndex n=11∨parityIndex n=12∨parityIndex n=14)
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5)
    (known:¬(parityIndex n=10∧μ.rowLen 0=5∧15≤armRadius n)):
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
  · have bounds:=index_radius_window hn
    have budget:=deep_narrow_budget hm bounds.1 bounds.2 two five known
    have H:=both_of_deep_narrow_rows μ (h₃::q::q₅::l) hm10 (by omega:0<armRadius n)
      budget A two five rows rfl
    intro p
    exact (H p).2 _ (largeTableau n hn) V

#print axioms deep_width_certificate
#print axioms deep_narrow_width
end
end KiwiLean.S0047

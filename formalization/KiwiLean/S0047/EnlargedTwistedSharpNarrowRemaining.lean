import KiwiLean.S0047.EnlargedTwistedSharpNarrowActual

/-! Complete literal narrow-width coverage outside the small explicit
residual list at source indices 10 and 12. This is a sufficient certificate
only; excluded cases must use other actual signed allocations. -/
namespace KiwiLean.S0047.ColumnLR
open OAI.Saxl ShortTail

def sharpUncovered (m r K:ℕ):Prop :=
  (m=10 ∧ ((K=2 ∧ 16≤r) ∨ (K=4 ∧ 17≤r) ∨ (K=5 ∧ (r=5 ∨ 7≤r)))) ∨
    (m=12 ∧ K=5 ∧ 15≤r)

instance (m r K:ℕ) : Decidable (sharpUncovered m r K) := by
  unfold sharpUncovered
  infer_instance

def reducedNarrowIndexCheck (m:ℕ):Bool :=
  (List.range (radiusLimit m+1)).all fun r=>
    (List.range 4).all fun k=>
      if sharpUncovered m r (k+2) then true else sharpWidthCheck m r (k+2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ten_twelve_narrow_certificate {m:ℕ}(hm:m=10∨m=12):
    reducedNarrowIndexCheck m=true:=by
  rcases hm with h|h <;> subst m <;> decide +kernel

theorem ten_twelve_reduced_budget {m r K:ℕ}(hm:m=10∨m=12)
    (odd:m%2=1→2*r<m+1)(even:m%2=0→2*r<3*m+6)(two:2≤K)(five:K≤5)
    (known:¬sharpUncovered m r K):
    SharpSlimBudget m r K:=by
  have rad:r≤radiusLimit m:=by unfold radiusLimit;split <;> omega
  have H:=List.all_eq_true.mp (ten_twelve_narrow_certificate hm) r (List.mem_range.mpr (by omega))
  have J:=List.all_eq_true.mp H (K-2) (List.mem_range.mpr (by omega))
  rw [show K-2+2=K by omega,ite_eq_right known] at J
  exact sharp_budget_of_check J

end KiwiLean.S0047.ColumnLR
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem ten_twelve_reduced_narrow_width (n:ℕ) (hn:65≤n)
    (hm:parityIndex n=10∨parityIndex n=12)
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5)
    (known:¬sharpUncovered (parityIndex n) (armRadius n) (μ.rowLen 0)):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have bounds:=index_radius_window hn
  exact narrow_width_of_sharp_budget n hn μ V two five
    (ten_twelve_reduced_budget hm bounds.1 bounds.2 two five known)

#print axioms ten_twelve_narrow_certificate
#print axioms ten_twelve_reduced_narrow_width
end
end KiwiLean.S0047

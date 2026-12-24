import KiwiLean.S0047.NarrowCriticalHookBounds
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open scoped BigOperators Classical

def firstRankBudget (j m:ℕ):Prop:=(j-1)*m+3*(m-j-1-(j-1))+(j+j.choose 2)≤demandPrefix m m
private instance (j m:ℕ):Decidable (firstRankBudget j m):=by unfold firstRankBudget;infer_instance

private theorem finiteBudgets : ∀j:Fin 9,∀m:Fin 24, 2≤j.val→10≤m.val→2*j.val≤m.val→
    (j.val-1).choose 2<m.val→((m.val=11 ∨ m.val=12)→j.val≤5)→m.val≤j.val.choose 2→firstRankBudget j.val m.val:=by
  decide

theorem all_first_budgets {m w v H j:ℕ} (hm:10≤m) (a:admissibleOrder m w v H j) (high:m≤j.choose 2):
    firstRankBudget j m:=by
  have fit:=admissible_fits hm a
  obtain ⟨jp,_,_,_,prev,tiny⟩:=a
  by_cases three:3*j≤m
  · have F:=Nat.choose_le_choose 2 (show j≤m by omega)
    have E:j+j.choose 2≤demandPrefix m m:=by rw [triangle_area];omega
    have B:=early_slope jp three _ (Nat.sub_add_cancel E)
    unfold firstRankBudget;omega
  have js:j<9:=by
    by_contra! h
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le h
    have E:=twice_choose_formula (9+s-1)
    rw [show 9+s-1=8+s by omega] at prev E
    nlinarith only [three,prev,E,Nat.zero_le (s*s),Nat.zero_le s]
  have ms:m<24:=by omega
  exact finiteBudgets ⟨j,js⟩ ⟨m,ms⟩ jp hm fit prev tiny high

theorem special_overflow (μ:YoungDiagram) {m t:ℕ} (special:m=11 ∨ m=12)
    (degree:μ.card=demandPrefix m m) (height:(5:ℕ).choose 2+1≤μ.colLen 0) (floor:4≤t):
    (overflow μ 5 t).card≤5:=by
  have below:overflow μ 5 t⊆overflow μ 5 (5-1):=by
    intro i hi
    have H:(5:ℕ).choose 2 < i.val ∧ t<μ.rowLen i.val:=(Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1,by omega⟩
  have B:=Finset.card_le_card below
  by_contra! bad
  have P:0<(overflow μ 5 (5-1)).card:=by omega
  have S:=width_count_mass μ height (Finset.card_pos.mp P)
  rw [degree] at S
  rcases special with rfl|rfl
  · change (10+1+_)*5≤66 at S;omega
  · change (10+1+_)*5≤78 at S;omega
#print axioms all_first_budgets
#print axioms special_overflow
end
end KiwiLean.S0047.NarrowGate

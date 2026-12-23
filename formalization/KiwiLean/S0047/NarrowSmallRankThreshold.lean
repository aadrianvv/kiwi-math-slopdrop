import KiwiLean.S0047.NarrowShapeCapacity
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem upper_from_few_or_height (μ:YoungDiagram) {j m:ℕ} (jp:2≤j) (fits:2*j≤m)
    (degree:μ.card=demandPrefix m m) (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (first:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1)
    (small:j.choose 2≤m) (capacity:∀i,residualHeight μ j i≤m-j-1)
    (gate:∀t:ℕ,j-1≤t→t≤m-j-1→t<μ.rowLen 3→(overflow μ j t).card≤j ∨ demandPrefix m (t+1)≤∑i,min (residualHeight μ j i) t):
    (∀t:ℕ,t<j-1→demandPrefix m t≤∑i,min (residualHeight μ j i) t) ∧
    (∀t:ℕ,j-1≤t→t≤m-j-1→demandPrefix m (t+1)≤∑i,min (residualHeight μ j i) t):=by
  let z:=residualHeight μ j
  let Z:=fun t=>∑i,min (z i) t
  have bal:=residual_area μ (by omega:0<j) width height
  rw [degree] at bal
  have remain:=concat_demand m (m-j) j
  have tail:(∑i:Fin j,(m-((m-j)+i.val)))=demandPrefix j j:=by apply sum_congr rfl;intro i _;omega
  rw [Nat.sub_add_cancel (by omega:j≤m),tail,triangle_area j] at remain
  change demandPrefix m (m-j)+(j.choose 2+j)=demandPrefix m m at remain
  have size:(∑i,residualHeight μ j i)=demandPrefix m (m-j):=by omega
  have upper(t:ℕ)(start:j-1≤t)(stop:t≤m-j-1):demandPrefix m (t+1)≤Z t:=by
    by_cases four:t<μ.rowLen 3
    · have R:=rank_with_tail_count μ jp (by omega:j≤m) degree first height (by omega:j≤t+1) (by omega:t≤m) four
      change demandPrefix m (t+1)≤∑i,min (residualHeight μ j i) t
      rcases gate t start stop four with smallTail|direct
      · omega
      · exact direct
    have V:=three_tall_rows μ (by omega:μ.rowLen 3≤t) capacity
    rw [size] at V
    have U:=tail_demand_floor m (m-j) (t+1) 3 (by omega) (by omega)
    rw [show m-j-(t+1)=m-j-1-t by omega,Nat.mul_comm _ 3] at U
    change demandPrefix m (t+1)≤∑i,min (residualHeight μ j i) t
    omega
  refine ⟨?_,upper⟩
  intro t ht
  have H:=upper (j-1) le_rfl (by omega)
  rw [show j-1+1=j by omega] at H
  have F:=prefix_closed (m:=m) (k:=j) (by omega)
  have I:(j-1)*m+m=j*m:=by rw [←Nat.succ_mul];congr 1;omega
  have B:(j-1)*m≤Z (j-1):=by omega
  have G:=min_rank_secant z (Nat.le_of_lt ht)
  have M:t*m≤Z t:=by
    apply Nat.le_of_mul_le_mul_right _ (by omega:0<j-1)
    calc t*m*(j-1)=((j-1)*m)*t:=by ac_rfl
         _≤_:=Nat.mul_le_mul_right t B
         _≤_:=G
  have h:=prefix_closed (m:=m) (k:=t) (by omega)
  change demandPrefix m t≤Z t
  omega
#print axioms upper_from_few_or_height
end
end KiwiLean.S0047.NarrowGate

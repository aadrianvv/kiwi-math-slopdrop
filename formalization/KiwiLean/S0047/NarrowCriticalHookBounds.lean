import KiwiLean.S0047.NarrowAdaptiveOrder
import KiwiLean.S0047.NarrowWidthReserve
import KiwiLean.S0047.NarrowSmallRankThreshold
import KiwiLean.S0047.NarrowShapeCapacity
import KiwiLean.S0047.NarrowLongTailRanks
/-! Full G/T inequalities in the common non-sparse regime where the
least hook order with C(j,2)≥m fits the shape. No residual tail-count
assumption, no bounded height, and no maximum row width in this lemma. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem residual_demand {j m:ℕ} (μ:YoungDiagram) (jp:0<j) (fits:j≤m)
    (degree:μ.card=demandPrefix m m) (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0):
    (∑i,residualHeight μ j i)=demandPrefix m (m-j):=by
  have bal:=residual_area μ jp width height
  have remain:=concat_demand m (m-j) j
  have tail:(∑i:Fin j,(m-((m-j)+i.val)))=demandPrefix j j:=by
    apply sum_congr rfl;intro i _;omega
  rw [Nat.sub_add_cancel fits,tail,triangle_area j] at remain
  change demandPrefix m (m-j)+(j.choose 2+j)=demandPrefix m m at remain
  rw [degree] at bal
  omega

lemma early_slope {m j:ℕ} (jp:2≤j) (scale:3*j≤m) (N:ℕ) (bal:N+(j+j.choose 2)=demandPrefix m m):
    (j-1)*m+3*(m-j-1-(j-1))≤N:=by
  have V:=triangle_area m
  have W:=prefix_closed (m:=m) (k:=m) (by omega)
  have A:=triangle_area j
  have B:=prefix_closed (m:=j) (k:=j) (by omega)
  have I:(j-1)*m+m=j*m:=by rw [←Nat.succ_mul];congr 1;omega
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le scale
  rw [show 3*j+s-j-1-(j-1)=j+s by omega]
  have P:=Nat.mul_le_mul_right s jp
  nlinarith [Nat.zero_le (j*j),Nat.zero_le (s*s)]

theorem unbound_width_ranks_floor (μ:YoungDiagram) {j m:ℕ} (jp:2≤j) (room:2*j≤m)
    (degree:μ.card=demandPrefix m m) (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (first:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1)
    (Clo:m≤j.choose 2) (Chi:j.choose 2≤m+j)
    (slope:(j-1)*m+3*(m-j-1-(j-1))+(j+j.choose 2)≤demandPrefix m m) (capacity:∀i,residualHeight μ j i≤m-j-1):
    (∀t:ℕ,t<j-1→demandPrefix m t≤∑i,min (residualHeight μ j i) t) ∧
    (∀t:ℕ,j-1≤t→t≤m-j-1→demandPrefix m (t+1)≤∑i,min (residualHeight μ j i) t):=by
  let z:=residualHeight μ j
  let Z:=fun t=>∑i,min (z i) t
  have total:=residual_demand μ (by omega:0<j) (by omega:j≤m) degree width height
  have sumZ t:(∑i,min (residualHeight μ j i) t)=Z t:=rfl
  have tall (t:ℕ) (start:j≤t+1) (stop:t≤m) (four:t+1≤μ.rowLen 3):
      (demandPrefix m (t+1)≤Z t) ∧ (t=j-1→t*m≤Z t):=by
    by_cases long:(overflow μ j t).Nonempty
    · have R:=many_shaved_rows μ long
      rw [sumZ] at R
      have M:=Nat.mul_le_mul_right t (by omega:m≤j.choose 2+1)
      have F:=prefix_closed (m:=m) (k:=t+1) (by omega)
      have J:=Nat.choose_le_choose 2 start
      rw [Nat.succ_mul] at F
      rw [Nat.mul_comm m t] at M
      exact ⟨by omega,fun _=>by omega⟩
    · have e:overflow μ j t=∅:=not_nonempty_iff_eq_empty.mp long
      have H:=rank_with_tail_count μ jp (by omega:j≤m) degree first height start stop four
      rw [e,card_empty,add_zero,sumZ] at H
      refine ⟨by omega,?_⟩
      rintro rfl
      have F:=prefix_closed (m:=m) (k:=j) (by omega)
      have I:(j-1)*m+m=j*m:=by rw [←Nat.succ_mul];congr 1;omega
      rw [show j-1+1=j by omega] at H
      omega
  have upper(t:ℕ)(start:j-1≤t)(stop:t≤m-j-1):demandPrefix m (t+1)≤Z t:=by
    by_cases H:t<μ.rowLen 3
    · exact (tall t (by omega) (by omega) H).1
    have V:=three_tall_rows μ (by omega:μ.rowLen 3≤t) capacity
    rw [total,sumZ] at V
    have U:=tail_demand_floor m (m-j) (t+1) 3 (by omega) (by omega)
    rw [show m-j-(t+1)=m-j-1-t by omega,Nat.mul_comm _ 3] at U
    omega
  have base:(j-1)*m≤Z (j-1):=by
    by_cases H:j≤μ.rowLen 3
    · exact (tall (j-1) (by omega) (by omega) (by omega)).2 rfl
    have V:=three_tall_rows μ (by omega:μ.rowLen 3≤j-1) capacity
    rw [sumZ] at V
    have bal:=residual_area μ (by omega:0<j) width height
    rw [degree] at bal
    omega
  refine ⟨?_,upper⟩
  intro t ht
  have G:=min_rank_secant z (Nat.le_of_lt ht)
  have M:t*m≤Z t:=by
    apply Nat.le_of_mul_le_mul_right _ (by omega:0<j-1)
    calc t*m*(j-1)=((j-1)*m)*t:=by ac_rfl
         _≤_:=Nat.mul_le_mul_right t base
         _≤_:=G
  have h:=prefix_closed (m:=m) (k:=t) (by omega)
  change demandPrefix m t≤Z t
  omega

theorem unbound_width_ranks (μ:YoungDiagram) {j m:ℕ} (jp:2≤j) (room:3*j≤m)
    (degree:μ.card=demandPrefix m m) (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (first:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1)
    (Clo:m≤j.choose 2) (Chi:j.choose 2≤m+j) (capacity:∀i,residualHeight μ j i≤m-j-1):
    (∀t:ℕ,t<j-1→demandPrefix m t≤∑i,min (residualHeight μ j i) t) ∧
    (∀t:ℕ,j-1≤t→t≤m-j-1→demandPrefix m (t+1)≤∑i,min (residualHeight μ j i) t):=by
  have B:=residual_area μ (by omega:0<j) width height
  rw [degree] at B
  exact unbound_width_ranks_floor μ jp (by omega) degree width height first Clo Chi (by have E:=early_slope jp room _ B;omega) capacity
#print axioms unbound_width_ranks
end
end KiwiLean.S0047.NarrowGate

import KiwiLean.S0047.NarrowRoutedCore
import KiwiLean.S0047.NarrowSmallApertures
import KiwiLean.S0047.NarrowCriticalHookBounds
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open OAI.Saxl Slonim Finset
open scoped BigOperators Classical
theorem order_threshold_narrow_both {m j:ℕ} (μ:YoungDiagram) (t:Tableau (staircase m).card μ)
    (jp:2≤j) (room:3*j≤m) (degree:μ.card=demandPrefix m m)
    (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (first:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1)
    (Clo:m≤j.choose 2) (Chi:j.choose 2≤m+j) (capacity:∀i,residualHeight μ j i≤m-j-1):
    ∀p:Bool,HasSignedCyclic t p:=by
  obtain ⟨S,F⟩:=unbound_width_ranks μ jp room degree width height first Clo Chi capacity
  apply geometric_narrow_both μ t jp (by omega) degree width height
  · intro l _ ll
    have C:=prefix_closed (m:=m) (k:=l) (by omega)
    have A:=S l ll
    omega
  · intro l lo hi
    have C:=prefix_closed (m:=m) (k:=l+1) (by omega)
    have A:=F l lo hi
    omega

/-- The complete manuscript narrow branch, on the real staircase square and
arbitrary target tableaux. No hook index, rank inequalities, or coefficient
evaluations are supplied by the caller. -/
theorem all_narrow_both {m:ℕ} (hm:10≤m) (μ:YoungDiagram) (t:Tableau (staircase m).card μ)
    (w2:2≤μ.rowLen 0) (wn:μ.rowLen 0≤m-1)
    (s4:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1):
    ∀p:Bool,HasSignedCyclic t p:=by
  have E:μ.card=(staircase m).card:=by simpa using (Fintype.card_congr t).symm
  have degree:μ.card=demandPrefix m m:=by
    rw [E]
    have X:=staircase_card_double m
    have Y:=twice_triangle m
    rw [Nat.mul_add,Nat.mul_one] at X
    omega
  obtain ⟨four,second⟩:=narrow_four_present μ hm degree wn s4
  obtain ⟨j,A,fit,B,which⟩:=actual_order hm w2 second (by omega:2≤μ.colLen 0)
  have copy:=A
  obtain ⟨jp,w,next,H,_,_⟩:=copy
  have h:j.choose 2+1≤μ.colLen 0:=by omega
  have cap:=automatic_capacity μ hm jp fit wn (by omega:μ.rowLen 1≤m-j) s4
  have X:(∀l:ℕ,l<j-1→demandPrefix m l≤∑i,min (residualHeight μ j i) l) ∧
       (∀l:ℕ,j-1≤l→l≤m-j-1→demandPrefix m (l+1)≤∑i,min (residualHeight μ j i) l):=by
    by_cases large:m≤j.choose 2
    · exact unbound_width_ranks_floor μ jp fit degree w h s4 large B.le (all_first_budgets hm A large) cap
    apply upper_from_few_or_height μ jp fit degree w h s4 (by omega) cap
    intro l start stop high
    rcases which with eqw|eqn|short|highC|special
    · right
      have m0:=μ.rowLen_anti 0 3 (by decide)
      have m1:=μ.rowLen_anti 1 3 (by decide)
      have m2:=μ.rowLen_anti 2 3 (by decide)
      have atj:l=j-1:=by omega
      subst l
      rw [show j-1+1=j by omega]
      exact solid_width_rank μ jp hm (by omega) degree eqw.symm h
    · have low:=four_short_of_second_bound μ jp (by omega:j≤m) (by omega:m-j≤μ.rowLen 1) s4
      omega
    · exact Or.inl (overflow_from_height μ j l short)
    · contradiction
    · obtain ⟨ms,rfl⟩:=special
      exact Or.inl (special_overflow μ ms degree h start)
  apply geometric_narrow_both μ t jp fit degree w h
  · intro l _ ll
    have C:=prefix_closed (m:=m) (k:=l) (by omega)
    have G:=X.1 l ll
    omega
  · intro l lo hi
    have C:=prefix_closed (m:=m) (k:=l+1) (by omega)
    have G:=X.2 l lo hi
    omega

#print axioms all_narrow_both
#print axioms order_threshold_narrow_both
end
end KiwiLean.S0047.NarrowGate

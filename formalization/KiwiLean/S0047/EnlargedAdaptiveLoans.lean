import KiwiLean.S0047.EnlargedAdaptiveShortTail
import KiwiLean.S0047.EnlargedAdaptiveOrdinaryCuts
import KiwiLean.S0047.EnlargedLowTarget
/-! The two loans are actual short-column loads on the last two leading
columns, not extra cells in the Ferrers diagram. Parity and all dummy
cuts are preserved by the same loads. -/
namespace KiwiLean.S0047.Adaptive
open OAI.Saxl ShortTail ShortTail.Greedy

def loanCols (a u v:ℕ):List ℕ:=if a=0 then [] else [u,v]
def loanLoads (a:ℕ):List ℕ:=if a=0 then [] else [a/2,(a+1)/2]

lemma loan_range {m r d q:ℕ}: borrow m r d q≤r ∧ borrow m r d q≤8 ∧
    (r%2=0→borrow m r d q%2=0):=by
  unfold borrow;split <;>omega

theorem loan_data {m r d q u:ℕ} (a:=borrow m r d q) (ident:a=borrow m r d q)
    (floor:q≤u) (size:a=0 ∨ 4≤q)
    (bound:u+(chosenDepth m d-1)*q≤boundCols m r d)
    (xs ys:List ℕ) (f:Fits ys (xs.map (min 4))) (mass:ys.sum=r-a)
    (par:r%2=1 ∨ ∀ i : ℕ, 0 < i → ys.count i%2=0)
    (all:∀t,waste xs ys t≤tailWaste r a q t):
    let U:=loanCols a u q++xs;let Y:=loanLoads a++ys
    Fits Y (U.map (min 4)) ∧ Y.sum=r ∧ (r%2=1 ∨ ∀ i : ℕ, 0 < i → Y.count i%2=0) ∧
      remain U Y=loanHead a u q++remain xs ys ∧
      ∀t,waste U Y t≤upperWaste m r d q t:=by
  have ⟨leR,le8,evenA⟩:=@loan_range m r d q
  rw [←ident] at leR le8 evenA
  dsimp only
  by_cases z:a=0
  · have Z:borrow m r d q=0:=ident.symm.trans z
    subst a
    simp only [loanCols,loanLoads,loanHead,Z,ite_true,List.nil_append]
    refine ⟨f,by simpa [Z] using mass,par,True.intro,?_⟩
    intro t;simpa only [upperWaste,Z,ite_true,Nat.add_zero,tailWaste] using all t
  · have Q:4≤q:=size.resolve_left z
    have T:u≤boundCols m r d-(chosenDepth m d-1)*q:=by omega
    let x:=a/2;let y:=(a+1)/2
    have X:x≤min 4 u:=by dsimp only [x];omega
    have Y:y≤min 4 q:=by dsimp only [y];omega
    have eq:x+y=a:=by dsimp only [x,y];omega
    simp only [loanCols,loanLoads,loanHead,ite_eq_right z,List.cons_append,List.nil_append]
    refine ⟨.cons X (.cons Y f),by simp only [List.sum_cons];omega,?_,rfl,?_⟩
    · rcases par with O|P
      · exact Or.inl O
      · by_cases O:r%2=1
        · exact Or.inl O
        · right;have E:=evenA (by omega)
          have xy:x=y:=by dsimp [x,y];omega
          intro i pos
          change (x::y::ys).count i%2=0
          rw [xy]
          by_cases h:y=i
          · rw [h,List.count_cons_self,List.count_cons_self];have:=P i pos;omega
          · rw [List.count_cons_of_ne h,List.count_cons_of_ne h];exact P i pos
    · intro t
      have W:=all t
      simp only [upperWaste,←ident,ite_eq_right z]
      change cell u x t+(cell q y t+waste xs ys t)≤_
      have L:cell u x t≤boundCols m r d-(chosenDepth m d-1)*q-x-t:=by unfold cell;split <;>omega
      have R:cell q y t≤q-y-t:=by unfold cell;split <;>omega
      change _≤tailWaste r a q t+((boundCols m r d-(chosenDepth m d-1)*q-x-t)+(q-y-t));omega

#print axioms loan_data
end KiwiLean.S0047.Adaptive

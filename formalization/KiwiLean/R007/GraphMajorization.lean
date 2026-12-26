import KiwiLean.R007.DegreeDeficit
import KiwiLean.R007.NeighborSwitch
/-! Closure of genuine simple-graph degree sequences under integer
majorization. Labels stay fixed and the target sequence may contain zeros. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace KiwiLean.R007
def RealizesSeq (N:ℕ)(w:ℕ→ℕ):Prop := ∃G:SimpleGraph (Fin N),∀i:Fin N,G.degree i=w i.val
theorem realize_one_step (N:ℕ)(w:ℕ→ℕ)(A:RealizesSeq N w)(a b:ℕ)(ab:a<b)(bN:b<N)
    (gap:w b+2≤w a):RealizesSeq N (moveUnit w a b) := by
  obtain ⟨G,H⟩:=A
  let i:Fin N:=⟨a,ab.trans bN⟩
  let j:Fin N:=⟨b,bN⟩
  have K:G.degree j+2≤G.degree i := by rw [H,H]; exact gap
  obtain ⟨S,P,Q,O⟩:=unit_degree_transfer G i j K
  refine ⟨S,?_⟩
  intro t
  by_cases e:t.val=a
  · have eq:t=i:=Fin.ext e
    subst t; change S.degree i=moveUnit w a b a
    rw [H] at P
    change S.degree i+1=w a at P
    rw [moveUnit,ite_eq_left rfl]
    omega
  by_cases f:t.val=b
  · have eq:t=j:=Fin.ext f
    subst t; change S.degree j=moveUnit w a b b
    rw [H] at Q
    simpa [moveUnit,ab.ne'] using Q
  · have ti:t≠i:=fun eq=>e (congrArg Fin.val eq)
    have tj:t≠j:=fun eq=>f (congrArg Fin.val eq)
    rw [O t ti tj,H]
    simp [moveUnit,e,f]
theorem realize_majorized (N:ℕ)(v g:ℕ→ℕ)(G:RealizesSeq N v)(anti:∀i j,i<j→j<N→ g j≤g i)
    (D:∀k≤N,pref g k≤pref v k)(eq:pref v N=pref g N):RealizesSeq N g := by
  obtain ⟨w,⟨K,H⟩,E⟩:=reached_by_transfers N g anti (RealizesSeq N) (realize_one_step N) v G D eq
  exact ⟨K,fun i=>(H i).trans (E i i.isLt)⟩
#print axioms realize_majorized
end KiwiLean.R007
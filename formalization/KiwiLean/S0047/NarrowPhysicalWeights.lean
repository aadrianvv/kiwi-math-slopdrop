import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fin.Basic
/-! Product weights on the actual physical alphabet. The upper letters are reversed
because the staircase tabloid's physical letter c has c+1 copies. Every nonzero
word consists of the specified lower letters and only upper letters in its free slots. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical
variable {K:Type*} [Fintype K] {d j:ℕ} (a r:K→ℕ)
abbrev ColWord (s:K→ℕ) (n:ℕ) := ∀k,Fin (s k)→Fin n
def upperCode (d:ℕ) {j:ℕ} (c:Fin j):Fin (d+j):=Fin.natAdd d (Fin.rev c)
def mergedWord (f:ColWord a d) (v:ColWord r j) (k:K):Fin (a k+r k)→Fin (d+j):=
  Fin.append (Fin.castAdd j ∘ f k) (upperCode d ∘ v k)

theorem upperCode_injective (d j:ℕ):Function.Injective (upperCode d (j:=j)):=by
  intro i l eq
  have E:Fin.rev i=Fin.rev l:=by apply Fin.ext;have H:=congrArg Fin.val eq;change d+_ =d+_ at H;omega
  simpa only [Fin.rev_rev] using congrArg Fin.rev E

def gateWeight (A:Fin j→ℝ) (f:ColWord a d) (k:K) (i:Fin (a k+r k)) (c:Fin (d+j)):ℝ:=
  Fin.append (fun l=>if c=Fin.castAdd j (f k l) then 1 else 0)
    (fun s=>Fin.addCases (fun _:Fin d=>0) (fun u:Fin j=>(A (Fin.rev u))^s.val) c) i

def wordWeight (A:Fin j→ℝ) (f:ColWord a d) (w:ColWord (fun k=>a k+r k) (d+j)):ℝ:=
  ∏k,∏i,gateWeight a r A f k i (w k i)

theorem mergedWeight (A:Fin j→ℝ) (f:ColWord a d) (v:ColWord r j):
    wordWeight a r A f (mergedWord a r f v) = ∏k,∏i,(A (v k i))^i.val:=by
  apply prod_congr rfl;intro k _
  rw [Fin.prod_univ_add]
  simp [gateWeight,mergedWord,upperCode,Function.comp_def,Fin.append_left,Fin.append_right]

omit [Fintype K] in
theorem merged_injective (f:ColWord a d):Function.Injective (mergedWord (j:=j) a r f):=by
  intro u v e;funext k i
  have E:=congrFun (congrFun e k) (Fin.natAdd (a k) i)
  apply upperCode_injective d j
  simpa only [mergedWord,Fin.append_right,Function.comp_apply] using E

omit [Fintype K] in
theorem merged_full (A:Fin j→ℝ) (f:ColWord a d) (w:ColWord (fun k=>a k+r k) (d+j))
    (nz:∀k i,gateWeight a r A f k i (w k i)≠0):∃v:ColWord r j,w=mergedWord a r f v:=by
  have left (k) (i:Fin (a k)): w k (Fin.castAdd (r k) i)=Fin.castAdd j (f k i):=by
    by_contra e
    have H:=nz k (Fin.castAdd (r k) i)
    simp [gateWeight,Fin.append_left,e] at H
  have right (k) (i:Fin (r k)): ∃c:Fin j,w k (Fin.natAdd (a k) i)=upperCode d c:=by
    let x:=w k (Fin.natAdd (a k) i)
    cases e:finSumFinEquiv.symm x with
    | inl l=>
      have X:x=Fin.castAdd j l:=by calc x = finSumFinEquiv (finSumFinEquiv.symm x) :=(finSumFinEquiv.apply_symm_apply x).symm
                                        _ = _ :=by rw [e];rfl
      have H:=nz k (Fin.natAdd (a k) i)
      change w k (Fin.natAdd (a k) i)=Fin.castAdd j l at X
      simp [gateWeight,Fin.append_right,X] at H
    | inr u=>
      refine ⟨Fin.rev u,?_⟩
      change x=_
      calc x = finSumFinEquiv (finSumFinEquiv.symm x) :=(finSumFinEquiv.apply_symm_apply x).symm
           _ = _ :=by rw [e];simp [upperCode]
  choose v hv using right
  refine ⟨v,?_⟩
  funext k i;induction i using Fin.addCases with
  | left i=>simpa only [mergedWord,Fin.append_left,Function.comp_apply] using left k i
  | right i=>simpa only [mergedWord,Fin.append_right,Function.comp_apply] using hv k i

theorem merged_of_weight_ne (A:Fin j→ℝ) (f:ColWord a d) (w:ColWord (fun k=>a k+r k) (d+j))
    (nz:wordWeight a r A f w≠0):∃v:ColWord r j,w=mergedWord a r f v:=by
  apply merged_full a r A f w;intro k i
  exact prod_ne_zero_iff.mp (prod_ne_zero_iff.mp nz k (mem_univ k)) i (mem_univ i)
#print axioms merged_of_weight_ne
#print axioms mergedWeight
end
end KiwiLean.S0047.NarrowGate

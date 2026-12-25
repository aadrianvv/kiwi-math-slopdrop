import KiwiLean.S0047.ParityIndex
import Mathlib.Tactic
/-! An adaptive even cut for a high hook below the two-arm width threshold.
It leaves two or four central columns and enough coloured capacity for the
head at every even index, including the two smallest indices 22 and 24. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
private lemma triangle_twice (n:ℕ):2*triangle n=n*(n+1):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [triangle_succ,Nat.mul_add,ih];ring

theorem hook_cut_budget {m:ℕ} (hm:22≤m) (even:m%2=0):
    let k:=2*((m-2)/4)
    10≤k ∧ k%2=0 ∧ 2*k+2≤m ∧ m≤2*k+4 ∧
      2*k≤triangle k ∧ 3*m+5≤triangle k+(2*m-2*k-2) ∧
      2*triangle k+3*m+5≤triangle m:=by
  let k:=2*((m-2)/4)
  have hk:10≤k:=by dsimp only [k];omega
  have E:k%2=0:=by dsimp only [k];omega
  have L:2*k+2≤m:=by dsimp only [k];omega
  have U:m≤2*k+4:=by dsimp only [k];omega
  have K:=triangle_twice k;have M:=triangle_twice m
  have KK:=Nat.mul_le_mul_right k hk
  have G:4*k+11≤triangle k:=by nlinarith
  have N:=Nat.mul_le_mul L (show 2*k+3≤m+1 by omega)
  change 10≤k ∧ k%2=0 ∧ 2*k+2≤m ∧ m≤2*k+4 ∧ 2*k≤triangle k ∧
      3*m+5≤triangle k+(2*m-2*k-2) ∧ 2*triangle k+3*m+5≤triangle m
  refine ⟨hk,E,L,U,by omega,by omega,?_⟩
  nlinarith
#print axioms hook_cut_budget
end
end KiwiLean.S0047.ColumnLR

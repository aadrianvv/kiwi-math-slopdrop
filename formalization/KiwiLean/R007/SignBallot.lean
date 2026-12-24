import KiwiLean.R007.Histogram
/-! An integer ballot bound for arbitrary deterministic (unequal)
increment sizes. A killed walk preserves or increases the first
moment of the potential x+1; no exchangeability is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

def signStep (z:ℤ) (b:Bool):ℤ:=if b then z else -z

def safe : {d:ℕ}→(Fin d→ℤ)→ℤ→(Fin d→Bool)→Prop
  | 0,_,x,_ => 0≤x
  | d+1,a,x,b => 0≤x ∧ @safe d (fun i=>a i.succ) (x+signStep (a 0) (b 0)) (fun i=>b i.succ)

def splitBits (d:ℕ):(Fin (d+1)→Bool) ≃ Bool×(Fin d→Bool) where
  toFun b:=(b 0,fun i=>b i.succ)
  invFun z:=Fin.cases z.1 z.2
  left_inv b:=by funext i;cases i using Fin.cases <;>rfl
  right_inv z:=by rcases z with ⟨b,t⟩;rfl

open Classical in
def paths {d:ℕ} (a:Fin d→ℤ) (x:ℤ):ℕ:=
  ∑b:Fin d→Bool,if safe a x b then 1 else 0
def budget {d:ℕ} (a:Fin d→ℤ):ℤ:=∑i,|a i|

theorem safe_start {d:ℕ} (a:Fin d→ℤ) (x:ℤ) (b:Fin d→Bool) (h:safe a x b):0≤x := by
  cases d with
  | zero=>exact h
  | succ d=>exact h.1

theorem bad_start {d:ℕ} (a:Fin d→ℤ) (x:ℤ) (hx:x<0):paths a x=0 := by
  classical
  unfold paths
  apply sum_eq_zero
  intro b _
  simp [show ¬safe a x b from fun h=>hx.not_ge (safe_start a x b h)]

theorem paths_rec {d:ℕ} (a:Fin (d+1)→ℤ) (x:ℤ) (hx:0≤x):
    paths a x=paths (fun i=>a i.succ) (x+a 0)+paths (fun i=>a i.succ) (x-a 0) := by
  classical
  unfold paths
  rw [←(splitBits d).symm.sum_comp (fun b=>if safe a x b then (1:ℕ) else 0),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp [splitBits,safe,hx,signStep,sub_eq_add_neg]

theorem ballot_potential (d:ℕ) (a:Fin d→ℤ) (x:ℤ) :
    (2:ℤ)^d*(1+x) ≤ (paths a x:ℤ)*(1+x+budget a) := by
  classical
  by_cases hx:0≤x
  · induction d generalizing x with
    | zero=>simp [paths,safe,hx,budget]
    | succ d ih =>
      let t:Fin d→ℤ:=fun i=>a i.succ
      have hnext (u:ℤ):(2:ℤ)^d*(1+u)≤(paths t u:ℤ)*(1+u+budget t) := by
        by_cases H:0≤u
        · exact ih t u H
        · rw [bad_start t u (lt_of_not_ge H),Nat.cast_zero,zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      have hp:=hnext (x+a 0)
      have hm:=hnext (x-a 0)
      have A:1+(x+a 0)+budget t≤1+x+(|a 0|+budget t):=by linarith [le_abs_self (a 0)]
      have B:1+(x-a 0)+budget t≤1+x+(|a 0|+budget t):=by linarith [neg_le_abs (a 0)]
      have P:=hp.trans (mul_le_mul_of_nonneg_left A (Int.natCast_nonneg _))
      have Q:=hm.trans (mul_le_mul_of_nonneg_left B (Int.natCast_nonneg _))
      rw [paths_rec a x hx, Nat.cast_add,show budget a=|a 0|+budget t from Fin.sum_univ_succ _]
      change _≤((paths t (x+a 0):ℤ)+(paths t (x-a 0):ℤ))*(1+x+(|a 0|+budget t))
      rw [add_mul,pow_succ]
      linear_combination P+Q
  · rw [bad_start a x (lt_of_not_ge hx),Nat.cast_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)

/-- Unbiased, independent signs on arbitrary integer increments
survive with probability at least 1/(1+sum of absolute increments).
The numerator is a literal count of sign assignments. -/
theorem signed_ballot_bound {d:ℕ} (a:Fin d→ℤ):
    (2:ℤ)^d ≤ (paths a 0:ℤ)*(1+budget a) := by simpa using ballot_potential d a 0

#print axioms signed_ballot_bound
end KiwiLean.R007.Switch


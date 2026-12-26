import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! Transferring one unit while preserving prefix-majorization. The current
profile need not stay sorted; only the target's original ordering matters. -/
set_option autoImplicit false
namespace KiwiLean.R007
open Finset
def pref (v:ℕ→ℕ)(k:ℕ):ℕ:=∑i∈range k,v i
def deficit (g v:ℕ→ℕ)(N:ℕ):ℕ := ∑i∈range N,(g i-v i)
def moveUnit (v:ℕ→ℕ)(a b i:ℕ):ℕ := if i=a then v i-1 else if i=b then v i+1 else v i
theorem prefix_move (v:ℕ→ℕ)(a b:ℕ)(hne:a≠b)(ha:0<v a)(k:ℕ):
    pref (moveUnit v a b) k+(if a<k then 1 else 0)=pref v k+(if b<k then 1 else 0) := by
  have E (i:ℕ):moveUnit v a b i+(if i=a then 1 else 0)=v i+(if i=b then 1 else 0) := by
    by_cases h:i=a
    · subst i; simp [moveUnit,hne]; omega
    · by_cases s:i=b
      · subst i; simp [moveUnit,hne.symm]
      · simp [moveUnit,h,s]
  have Q:=Finset.sum_congr (s₁:=range k) rfl (fun i _=>E i)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,pref] using Q
theorem deficit_move (g v:ℕ→ℕ)(a b N:ℕ)(hne:a≠b)(hb:b<N)(ha:g a<v a)(hdef:v b<g b):
    deficit g (moveUnit v a b) N+1=deficit g v N := by
  have E (i:ℕ):(g i-moveUnit v a b i)+(if i=b then 1 else 0)=g i-v i := by
    by_cases h:i=a
    · subst i; simp [moveUnit,hne]; omega
    · by_cases s:i=b
      · subst i; simp [moveUnit,h]; omega
      · simp [moveUnit,h,s]
  have Q:=Finset.sum_congr (s₁:=range N) rfl (fun i _=>E i)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,hb,ite_true,deficit] using Q
theorem raise_before_first_deficit (g v:ℕ→ℕ)(N b:ℕ)(hb:b<N)(hg:v b<g b)
    (earlier:∀i<b,g i≤v i)(D:∀k≤N,pref g k≤pref v k):
    ∃a<b,g a<v a ∧ ∀k≤N,pref g k≤pref (moveUnit v a b) k := by
  have ex:∃a<b,g a<v a := by
    by_contra! ne
    have H:=Finset.sum_le_sum (s:=range b) (fun i hi=>ne i (mem_range.mp hi))
    have K:=D (b+1) hb
    simp only [pref,sum_range_succ] at K
    omega
  obtain ⟨a,ab,ha⟩:=ex
  refine ⟨a,ab,ha,?_⟩
  intro k hk
  have E:=prefix_move v a b ab.ne (by omega) k
  have G:=D k hk
  by_cases aK:a<k
  · by_cases bK:b<k
    · simp [aK,bK] at E; omega
    · have LT:pref g k<pref v k:=Finset.sum_lt_sum
          (fun i hi=>earlier i ((mem_range.mp hi).trans_le (Nat.le_of_not_gt bK))) ⟨a,mem_range.mpr aK,ha⟩
      simp [aK,bK] at E; omega
  · have bK:¬b<k:=by omega
    simp [aK,bK] at E; omega
#print axioms prefix_move
#print axioms deficit_move
#print axioms raise_before_first_deficit
end KiwiLean.R007
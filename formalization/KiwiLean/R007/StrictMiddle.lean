import KiwiLean.R007.PrefixTransfers
import Mathlib.Data.Finset.Max
/-! An integral, strictly decreasing profile between a weak-majorization
pair, with any prescribed intermediate sum. Add a unit just after the
last tight prefix; strictness is preserved by the neighbouring slack. -/
set_option autoImplicit false
namespace KiwiLean.R007
open Finset
def StrictOn (v:ℕ→ℕ)(d:ℕ):Prop := ∀i j,i<j→j<d→v j<v i
def bumpAt (v:ℕ→ℕ)(t i:ℕ):ℕ := v i+(if t=i then 1 else 0)
theorem pref_bump (v:ℕ→ℕ)(t k:ℕ):
    pref (bumpAt v t) k=pref v k+(if t<k then 1 else 0) := by
  simp [pref,bumpAt,Finset.sum_add_distrib]
theorem lift_strict_prefix (a l:ℕ→ℕ)(d:ℕ)(sa:StrictOn a d)(sl:StrictOn l d)
    (bounds:∀k≤d,pref a k≤pref l k)(gap:pref a d<pref l d):
    ∃t<d,StrictOn (bumpAt a t) d ∧ ∀k≤d,pref (bumpAt a t) k≤pref l k := by
  let tight:=(range (d+1)).filter (fun k=>pref a k=pref l k)
  have z:0∈tight:=Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ d),by simp [pref]⟩
  let t:=tight.max' ⟨0,z⟩
  have tM:=tight.max'_mem ⟨0,z⟩
  change t∈tight at tM
  have Mem (k:ℕ):k∈tight ↔ k≤d ∧ pref a k=pref l k :=by simp [tight]
  obtain ⟨td,E⟩:=(Mem t).mp tM
  have ltD:t<d := by
    refine lt_of_le_of_ne td ?_
    intro et
    exact gap.ne (by simpa only [et] using E)
  have slack (k:ℕ)(tk:t<k)(kd:k≤d):pref a k<pref l k := by
    apply lt_of_le_of_ne (bounds k kd)
    intro eq
    have X:=tight.le_max' k ((Mem k).mpr ⟨kd,eq⟩)
    exact (Nat.not_le_of_lt tk) X
  have stepA a' k : pref a' (k+1)=pref a' k+a' k := Finset.sum_range_succ _ _
  have next:=slack (t+1) (Nat.lt_succ_self t) ltD
  rw [stepA,stepA,E] at next
  have above (i:ℕ)(hit:i<t):a t+1<a i := by
    let u:=t-1
    have et:u+1=t:=by dsimp [u]; omega
    have ut:u<t:=by omega
    have B:=bounds u (by omega)
    have Q:pref a (u+1)=pref l (u+1):=by rw [et,E]
    rw [stepA,stepA] at Q
    have Sl:=sl u t ut ltD
    have val:a t+1<a u:=by omega
    by_cases h:i=u
    · simpa only [h] using val
    · exact val.trans (sa i u (by dsimp [u] at *; omega) (by omega))
  refine ⟨t,ltD,?_,?_⟩
  · intro i j ij jd
    by_cases jt:j=t
    · subst j
      simpa [bumpAt,ne_of_gt ij] using above i ij
    · have h:=sa i j ij jd
      by_cases it:i=t <;> simp [bumpAt,Ne.symm jt,it,Ne.symm] at * <;> omega
  · intro k kd
    rw [pref_bump]
    by_cases lt:t<k
    · simp [lt]; exact slack k lt kd
    · simp [lt]; exact bounds k kd
#print axioms lift_strict_prefix
end KiwiLean.R007
import KiwiLean.R007.StrictMiddle
set_option autoImplicit false
namespace KiwiLean.R007
theorem middle_at_total (a l:ℕ→ℕ)(d:ℕ)(sa:StrictOn a d)(sl:StrictOn l d)
    (bounds:∀k≤d,pref a k≤pref l k)(S:ℕ)(lo:pref a d≤S)(hi:S≤pref l d):
    ∃c:ℕ→ℕ,StrictOn c d ∧ (∀i,a i≤c i) ∧ (∀k≤d,pref a k≤pref c k ∧ pref c k≤pref l k) ∧ pref c d=S := by
  have H (m:ℕ)(hm:pref a d+m≤pref l d):
      ∃c:ℕ→ℕ,StrictOn c d ∧ (∀i,a i≤c i) ∧ (∀k≤d,pref a k≤pref c k ∧ pref c k≤pref l k) ∧ pref c d=pref a d+m := by
    induction m with
    | zero => exact ⟨a,sa,fun _=>le_rfl,fun k h=>⟨le_rfl,bounds k h⟩,by omega⟩
    | succ m ih =>
      obtain ⟨c,sc,ca,B,T⟩:=ih (by omega)
      obtain ⟨t,td,sc',B'⟩:=lift_strict_prefix c l d sc sl (fun k h=>(B k h).2) (by omega)
      refine ⟨bumpAt c t,sc',fun i=>(ca i).trans (Nat.le_add_right _ _),fun k kd=>⟨?_,B' k kd⟩,?_⟩
      · rw [pref_bump]
        exact ((B k kd).1).trans (Nat.le_add_right _ _)
      · rw [pref_bump,ite_eq_left td,T]; omega
  have ee:pref a d+(S-pref a d)=S:=by omega
  simpa only [ee] using H (S-pref a d) (by omega)
#print axioms middle_at_total
end KiwiLean.R007
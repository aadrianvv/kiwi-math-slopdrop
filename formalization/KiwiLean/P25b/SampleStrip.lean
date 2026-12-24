import KiwiLean.P25b.StripRules

/-! R408 §6. Count a longest initial stretch before a low node or
elastic edge. Passing from one chosen occurrence to the next costs
at most three level-k occurrences, since two consecutive suppressed
pairs cannot both be irreducible. -/

namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {Q : Finset (Products P)}
    {N : ℕ} {t : Picture Q N} {k : ℕ}

def passes : Picture Q N → ℕ
  | .pass _ _ x => passes x + 1
  | .tip .. | .gate .. | .fork .. => 0

def stretch (k : ℕ) : Picture Q N → ℕ
  | .tip _ _ _ => 1
  | .gate _ _ _ => 2
  | .pass a _ x => if a.level.val < k then 0 else
      stretch k x + if a.level.val = k then 1 else 0
  | .fork a _ x y => if a.level.val < k then 0 else
      max (stretch k x) (stretch k y) + if a.level.val = k then 1 else 0

theorem passes_le (h : AllNodes (fun x => ¬ Reducible x) t) : passes t ≤ 2 := by
  cases t with
  | pass a L x =>
    cases x with
    | pass b M y =>
      cases y with
      | pass c R z =>
        have p : ¬ min a.level c.level ≤ b.level := h.1
        have q : ¬ min b.level z.top.level ≤ c.level := h.2.1
        exact False.elim ((le_total c.level b.level).elim
          (fun e => p ((min_le_right ..).trans e)) (fun e => q ((min_le_left ..).trans e)))
      | _ => exact le_rfl
    | _ => exact Nat.le_succ 1
  | _ => exact Nat.zero_le _

/-- The gate and terminal cases are charged a conservative two and
one. Strictly more than two occurrences guarantee a real k node. -/
theorem first_hit (h : 2 < stretch k t) :
    ∃ (y : Picture Q N) (L : Context P), Strip k t y L ∧
      y.top.level.val = k ∧ stretch k t = stretch k y := by
  induction t with
  | tip | gate => simp [stretch] at h
  | pass a L x ih =>
    by_cases same : a.level.val = k
    · exact ⟨_,_,.nil _,same,rfl⟩
    rw [stretch,ite_eq_right same,add_zero] at h ⊢
    split at h
    · omega
    rename_i hi
    obtain ⟨y,R,s,e,f⟩ := ih h
    exact ⟨_,_,.pass (not_lt.mp hi) s,e,(ite_eq_right hi).trans f⟩
  | fork a o x y li ri =>
    by_cases same : a.level.val = k
    · exact ⟨_,_,.nil _,same,rfl⟩
    rw [stretch,ite_eq_right same,add_zero] at h ⊢
    split at h
    · omega
    rename_i hi
    rw [ite_eq_right hi]
    rcases le_total (stretch k y) (stretch k x) with le|le
    · rw [max_eq_left le] at h ⊢
      obtain ⟨z,R,s,e,f⟩ := li h
      exact ⟨_,_,.left (not_lt.mp hi) s,e,f⟩
    rw [max_eq_right le] at h ⊢
    obtain ⟨z,R,s,e,f⟩ := ri h
    exact ⟨_,_,.right (not_lt.mp hi) s,e,f⟩

theorem next_branch (h : t.passes + 2 < stretch k t) :
    ∃ (y : Picture Q N) (L : Context P), Strip k t y L ∧
      y.branches < t.branches ∧ stretch k t ≤ stretch k y + t.passes + 1 := by
  induction t with
  | tip | gate => simp [passes,stretch] at h
  | pass a L x ih =>
    rw [passes,stretch] at h
    split at h
    · omega
    rename_i hi
    obtain ⟨y,R,s,b,r⟩ := ih (by split at h <;> omega)
    refine ⟨_,_,.pass (not_lt.mp hi) s,b,?_⟩
    rw [passes,stretch,ite_eq_right hi]
    split <;> omega
  | fork a o x y =>
    rw [passes,stretch] at h
    split at h
    · omega
    rename_i hi
    rcases le_total (stretch k y) (stretch k x) with le|le
    · refine ⟨_,_,.left (not_lt.mp hi) (.nil x),by rw [branches]; omega,?_⟩
      rw [stretch,ite_eq_right hi,max_eq_left le,passes]
      split <;> omega
    refine ⟨_,_,.right (not_lt.mp hi) (.nil y),by rw [branches]; omega,?_⟩
    rw [stretch,ite_eq_right hi,max_eq_right le,passes]
    split <;> omega

/-- Select n+1 occurrences, losing a nonempty side block on every
selected interval. -/
theorem sample (n : ℕ) (rd : AllNodes (fun x => ¬ Reducible x) t)
    (h : 3*n+5 < stretch k t) :
    ∃ (s : ℕ → Picture Q N) (L : ℕ → Context P) (U : Context P), Strip k t (s 0) U ∧
      (∀ i, i ≤ n → (s i).top.level.val = k) ∧
      ∀ i, i < n → Strip k (s i) (s (i+1)) (L i) ∧ (s (i+1)).branches < (s i).branches := by
  induction n generalizing t with
  | zero =>
    obtain ⟨y,R,s,e,_⟩ := first_hit (show 2 < stretch k t by omega)
    exact ⟨fun _ => y,fun _ => [],R,s,fun _ _ => e,by simp⟩
  | succ n ih =>
    obtain ⟨x,R,p,e,r⟩ := first_hit (show 2 < stretch k t by omega)
    have small := passes_le (p.all rd)
    obtain ⟨y,M,q,d,m⟩ := next_branch (k := k) (t := x) (by omega)
    obtain ⟨s,L,U,u,lev,links⟩ := ih (q.all (p.all rd)) (by omega)
    let s' : ℕ → Picture Q N := fun i => Nat.casesOn i x s
    let L' : ℕ → Context P := fun i => Nat.casesOn i (M ++ U) L
    refine ⟨s',L',R,p,?_,?_⟩
    · rintro (_|i) le
      · exact e
      exact lev i (by omega)
    rintro (_|i) le
    · exact ⟨q.append u,u.mono.trans_lt d⟩
    exact links i (by omega)

#print axioms sample
end KiwiLean.P25b.Surgery.Picture

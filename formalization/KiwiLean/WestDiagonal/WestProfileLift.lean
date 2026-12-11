import KiwiLean.WestDiagonal.WestProfileProgram

namespace KiwiLean.Wave56_7

def ProfileRefines (g G : Array (Option Nat)) : Prop :=
  ∀ (i k : Nat), g[i]?.join = some k → G[i]?.join = some k

theorem ProfileRefines.refl (g : Array (Option Nat)) : ProfileRefines g g :=
  fun _ _ h => h

theorem ProfileRefines.trans {p q r : Array (Option Nat)}
    (hpq : ProfileRefines p q) (hqr : ProfileRefines q r) : ProfileRefines p r :=
  fun _ _ h => hqr _ _ (hpq _ _ h)

theorem profileGap_ok_iff (g : Array (Option Nat)) (j k : Nat) :
    profileGap g j = .ok k ↔ g[j]?.join = some k := by
  unfold profileGap
  cases h : g[j]?.join <;> simp

theorem profileGap_error_iff (g : Array (Option Nat)) (j i : Nat) :
    profileGap g j = .error i ↔ g[j]?.join = none ∧ j=i := by
  unfold profileGap
  cases h : g[j]?.join <;> simp

theorem GapProgram.eval_ok_refines {p q : Array (Option Nat)} {α : Type}
    (h : ProfileRefines p q) (P : GapProgram α) {v : α} (hp : P.eval p = .ok v) :
    P.eval q = .ok v := by
  induction P with
  | done a => exact hp
  | query j k ih =>
    unfold GapProgram.eval at hp ⊢
    cases E : profileGap p j with
    | error i => simp [E] at hp
    | ok x =>
      have EE := (profileGap_ok_iff q j x).mpr (h j x ((profileGap_ok_iff p j x).mp E))
      rw [EE]
      exact ih x (by simpa [E] using hp)

theorem GapProgram.eval_error_leaves_none {p : Array (Option Nat)} {α : Type}
    (P : GapProgram α) {j : Nat} (h : P.eval p = .error j) :
    p[j]?.join = none := by
  induction P with
  | done a => simp [GapProgram.eval] at h
  | query i k ih =>
    unfold GapProgram.eval at h
    cases E : profileGap p i with
    | error e =>
      have hj : e=j := by simpa [E] using h
      obtain ⟨hl,hi⟩ := (profileGap_error_iff _ _ _).mp E
      simpa [hi,hj] using hl
    | ok x => exact ih x (by simpa [E] using h)

theorem GapProgram.eval_error_refines_has_value {p q : Array (Option Nat)} {α : Type}
    (h : ProfileRefines p q) (P : GapProgram α) {j : Nat} {v : α}
    (hp : P.eval p = .error j) (hq : P.eval q = .ok v) :
    ∃ k, q[j]?.join = some k := by
  induction P with
  | done a => simp [GapProgram.eval] at hp
  | query i k ih =>
    unfold GapProgram.eval at hp hq
    cases E : profileGap p i with
    | error e =>
      have hj : e=j := by simpa [E] using hp
      obtain ⟨_,hi⟩ := (profileGap_error_iff _ _ _).mp E
      have EIQ : i=j := hi.trans hj
      cases Z : profileGap q i with
      | error e => simp [Z] at hq
      | ok x => exact ⟨x,EIQ ▸ (profileGap_ok_iff q i x).mp Z⟩
    | ok x =>
      have EE := (profileGap_ok_iff q i x).mpr (h i x ((profileGap_ok_iff p i x).mp E))
      exact ih x (by simpa [E] using hp) (by simpa [EE] using hq)

theorem profileBad_refines {p q : Array (Option Nat)} (h : ProfileRefines p q)
    {o : List Nat} {v : Bool} (hp : profileBad o p=.ok v) :
    profileBad o q=.ok v := by
  rw [← programBad_eval] at hp ⊢
  exact GapProgram.eval_ok_refines h _ hp

theorem profileBad_error_none {p : Array (Option Nat)} {o : List Nat} {j : Nat}
    (h : profileBad o p=.error j) : p[j]?.join=none := by
  rw [← programBad_eval] at h
  exact GapProgram.eval_error_leaves_none _ h

theorem profileBad_error_has_of_refines {p q : Array (Option Nat)} {o : List Nat} {j : Nat}
    {v : Bool} (h : ProfileRefines p q) (hp : profileBad o p=.error j) (hq : profileBad o q=.ok v) :
    ∃ k, q[j]?.join=some k := by
  rw [← programBad_eval] at hp hq
  exact GapProgram.eval_error_refines_has_value h _ hp hq

theorem profileSet_refines {p : Array (Option Nat)} {j k : Nat} (h : p[j]?.join=none) :
    ProfileRefines p (p.set! j (some k)) := by
  intro i x hx
  by_cases hj : j=i
  · subst i; simp [h] at hx
  · simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne hj] using hx

theorem profileSet_refines_of_value {p q : Array (Option Nat)} {j k : Nat}
    (h : ProfileRefines p q) (hq : q[j]?.join=some k) :
    ProfileRefines (p.set! j (some k)) q := by
  intro i x hx
  by_cases hj : j=i
  · subst i
    by_cases H : j<p.size
    · have hK : k=x := by simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt H] using hx
      exact hK ▸ hq
    · have hZ : (p.setIfInBounds j (some k))[j]? = none := by simpa using H
      simp [hZ] at hx
  · apply h
    simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne hj] using hx

#print axioms profileBad_error_has_of_refines
end KiwiLean.Wave56_7

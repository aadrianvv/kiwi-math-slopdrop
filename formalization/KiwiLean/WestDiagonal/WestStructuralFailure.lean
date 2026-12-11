import KiwiLean.WestDiagonal.WestCapsSignatures
import KiwiLean.WestDiagonal.WestTopPassCriterion

namespace KiwiLean.Wave56_7

def TailDominates (A B : List ℕ) : Prop :=
  (B = [] ∧ A ≠ []) ∨ ∃ z ∈ B, Caps (A++B) z

theorem tailDominates_perm {A A' B B' : List ℕ} (hA : A.Perm A') (hB : B.Perm B') :
    TailDominates A B ↔ TailDominates A' B' := by
  have E₁ : B = [] ↔ B' = [] :=
    ⟨fun h => (hB.symm.trans (List.Perm.of_eq h)).eq_nil, fun h => (hB.trans (List.Perm.of_eq h)).eq_nil⟩
  have E₂ : A = [] ↔ A' = [] :=
    ⟨fun h => (hA.symm.trans (List.Perm.of_eq h)).eq_nil, fun h => (hA.trans (List.Perm.of_eq h)).eq_nil⟩
  have hm (x : ℕ) : x ∈ A++B ↔ x ∈ A'++B' := (hA.append hB).mem_iff
  unfold TailDominates
  simp only [E₁,ne_eq,E₂]
  constructor
  · rintro (h | ⟨z,hz,hcap⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z,hB.mem_iff.mp hz,fun x hx => hcap x ((hm x).mpr hx)⟩
  · rintro (h | ⟨z,hz,hcap⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z,hB.mem_iff.mpr hz,fun x hx => hcap x ((hm x).mp hx)⟩

theorem stable_sort_append {A B : List ℕ} (hN : (A++B).Nodup) :
    StableEnd (westStackSort A ++ westStackSort B) ↔ TailDominates A B := by
  by_cases h : B = []
  · subst B
    simp only [westStackSort_nil,List.append_nil,TailDominates,true_and,List.not_mem_nil,false_and,
      exists_false,or_false] at hN ⊢
    exact ⟨fun h => fun he => h.ne_nil (by simp [he]),westStackSort_stable hN⟩
  · rw [stable_sort_append_nonempty hN h,TailDominates]
    simp [h]

theorem stable_three_sorted {A B C : List ℕ} (hN : (A++B++C).Nodup) :
    StableEnd (westStackSort A ++ westStackSort B ++ westStackSort C) ↔
      (C = [] ∧ TailDominates A B) ∨ ∃ z ∈ C, Caps (A++B++C) z := by
  by_cases hC : C = []
  · subst C
    simpa using stable_sort_append (by simpa using hN : (A++B).Nodup)
  · have H := List.nodup_append'.mp hN
    have H' := List.nodup_append'.mp H.1
    have hu := (westStackSort_perm A H'.1).append (westStackSort_perm B H'.2.1)
    have hSC := westStackSort_perm C H.2.1
    have HP : (westStackSort A ++ westStackSort B ++ westStackSort C).Perm (A++B++C) :=
      hu.append hSC
    have HN := HP.nodup_iff.mpr hN
    have h₀ : westStackSort C ≠ [] := fun h => hC ((westStackSort_empty_iff _ H.2.1).mp h)
    have hLast (z : ℕ) :
        (westStackSort A ++ westStackSort B ++ westStackSort C).getLast? = some z ↔
        (westStackSort C).getLast? = some z := by
      rw [List.getLast?_append,List.getLast?_eq_some_getLast h₀]
      rfl
    simp only [hC,false_and,false_or]
    constructor
    · intro h
      obtain ⟨z,hz,hCap⟩ := stable_last_max h
      have hz' := (hLast _).mp hz
      have hMem : z ∈ westStackSort C := by
        obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz'; simp [hl]
      exact ⟨z,hSC.mem_iff.mp hMem,fun x hx => hCap _ (HP.mem_iff.mpr hx)⟩
    · rintro ⟨z,hz,hCap⟩
      have hCapC : Caps C z := fun x hx => hCap _ (List.mem_append_right _ hx)
      apply stable_of_last_max HN ((hLast _).mpr (westStackSort_last_max H.2.1 hz hCapC))
      exact fun x hx => hCap _ (HP.mem_iff.mp hx)

def TwoCapShape (w : List ℕ) : Prop :=
  ∃ (A B : List ℕ) (a b : ℕ),
    w = A ++ a :: (B ++ [b]) ∧ Caps w a ∧ Caps B b ∧ TailDominates A B

def ThreeCapShape (w : List ℕ) : Prop :=
  ∃ (A B C : List ℕ) (a b c : ℕ),
    w = A ++ a :: (B ++ b :: (C ++ [c])) ∧ Caps w a ∧ Caps (B ++ b :: (C ++ [c])) b ∧
      Caps C c ∧ ((C = [] ∧ TailDominates A B) ∨ ∃ z ∈ C, Caps (A++B++C) z)

theorem twoCapShape_iff {w : List ℕ} (hN : w.Nodup) :
    ((westPreFlush w).length+2 = w.length ∧ StableEnd (westPreFlush w)) ↔ TwoCapShape w := by
  constructor
  · rintro ⟨hL,hS⟩
    obtain ⟨A,B,a,b,hW,hA,hB,hP⟩ := westPreFlush_loss_two_shape hN hL
    have hAB : (A++B).Nodup :=
      ((List.sublist_append_left B [b]).cons a).append_left A |>.nodup (hW ▸ hN)
    exact ⟨A,B,a,b,hW,hA,hB,(stable_sort_append hAB).mp (hP ▸ hS)⟩
  · rintro ⟨A,B,a,b,rfl,hA,hB,hS⟩
    have hAB : (A++B).Nodup :=
      ((List.sublist_append_left B [b]).cons a).append_left A |>.nodup hN
    obtain ⟨hP,hL⟩ := west_two_caps_eval A B a b hN hA hB
    exact ⟨hL,hP.symm ▸ (stable_sort_append hAB).mpr hS⟩

theorem delete_caps_three_nodup {A B C : List ℕ} {a b c : ℕ}
    (hN : (A ++ a :: (B ++ b :: (C ++ [c]))).Nodup) : (A++B++C).Nodup := by
  have hc : List.Sublist C (b :: (C++[c])) := (List.sublist_append_left C [c]).cons _
  have hb : List.Sublist (B++C) (a :: (B++b::(C++[c]))) := (hc.append_left B).cons _
  rw [List.append_assoc]
  exact (hb.append_left A).nodup hN

theorem threeCapShape_iff {w : List ℕ} (hN : w.Nodup) :
    ((westPreFlush w).length+3 = w.length ∧ StableEnd (westPreFlush w)) ↔ ThreeCapShape w := by
  constructor
  · rintro ⟨hL,hS⟩
    obtain ⟨A,B,C,a,b,c,hW,hA,hB,hC,hP⟩ := westPreFlush_loss_three_shape hN hL
    exact ⟨A,B,C,a,b,c,hW,hA,hB,hC,(stable_three_sorted (delete_caps_three_nodup (hW ▸ hN))).mp (hP ▸ hS)⟩
  · rintro ⟨A,B,C,a,b,c,rfl,hA,hB,hC,hS⟩
    obtain ⟨hP,hL⟩ := west_three_caps_eval A B C a b c hN hA hB hC
    exact ⟨hL,hP.symm ▸ (stable_three_sorted (delete_caps_three_nodup hN)).mpr hS⟩

#print axioms twoCapShape_iff
#print axioms threeCapShape_iff
end KiwiLean.Wave56_7

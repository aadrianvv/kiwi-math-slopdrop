import KiwiLean.WestDiagonal.WestFlushShape

namespace KiwiLean.Wave56_7

theorem west_two_caps_eval (A B : List ℕ) (a b : ℕ)
    (hN : (A ++ a :: (B ++ [b])).Nodup) (hA : Caps (A ++ a :: (B ++ [b])) a)
    (hB : Caps B b) :
    westPreFlush (A ++ a :: (B ++ [b])) = westStackSort A ++ westStackSort B ∧
      (westPreFlush (A ++ a :: (B ++ [b]))).length+2 = (A ++ a :: (B ++ [b])).length := by
  have H := List.nodup_append'.mp hN
  have ha : a ∉ A := fun h => H.2.2 h (by simp)
  have HB := List.nodup_append'.mp (List.nodup_cons.mp H.2.1).2
  have hb : b ∉ B := fun h => HB.2.2 h (by simp)
  have hBb : Caps (B ++ [b]) b := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hB _ hx
    · exact le_of_eq (List.mem_singleton.mp hx)
  have he : westPreFlush (A ++ a :: (B ++ [b])) = westStackSort A ++ westStackSort B := by
    rw [westPreFlush_split _ _ _ ha hA,westPreFlush_split B [] b hb hBb]
    simp
  refine ⟨he,?_⟩
  rw [he]
  simp only [List.length_append,List.length_cons,List.length_nil,
    (westStackSort_perm A H.1).length_eq,(westStackSort_perm B HB.1).length_eq]
  omega

theorem west_three_caps_eval (A B C : List ℕ) (a b c : ℕ)
    (hN : (A ++ a :: (B ++ b :: (C ++ [c]))).Nodup)
    (hA : Caps (A ++ a :: (B ++ b :: (C ++ [c]))) a)
    (hB : Caps (B ++ b :: (C ++ [c])) b) (hC : Caps C c) :
    westPreFlush (A ++ a :: (B ++ b :: (C ++ [c]))) =
      westStackSort A ++ westStackSort B ++ westStackSort C ∧
        (westPreFlush (A ++ a :: (B ++ b :: (C ++ [c])))).length+3 =
          (A ++ a :: (B ++ b :: (C ++ [c]))).length := by
  have H := List.nodup_append'.mp hN
  have ha : a ∉ A := fun h => H.2.2 h (by simp)
  obtain ⟨he,hl⟩ := west_two_caps_eval B C b c (List.nodup_cons.mp H.2.1).2 hB hC
  refine ⟨?_,?_⟩
  · rw [westPreFlush_split _ _ _ ha hA,he,List.append_assoc]
  · rw [westPreFlush_split _ _ _ ha hA]
    simp only [List.length_append,List.length_cons,List.length_nil,(westStackSort_perm A H.1).length_eq] at hl ⊢
    omega

/-- Stability after concatenating two ordinary outputs is decided by
which of the two original blocks contains the overall maximum. -/
theorem stable_sort_append_nonempty {A B : List ℕ} (hN : (A++B).Nodup) (hB : B ≠ []) :
    StableEnd (westStackSort A ++ westStackSort B) ↔ ∃ z ∈ B, Caps (A++B) z := by
  obtain ⟨hNA,hNB,_⟩ := List.nodup_append'.mp hN
  have H := (westStackSort_perm A hNA).append (westStackSort_perm B hNB)
  have hN' := H.nodup_iff.mpr hN
  have hLast (x : ℕ) :
      (westStackSort A ++ westStackSort B).getLast? = some x ↔
      (westStackSort B).getLast? = some x := by
    have HN : westStackSort B ≠ [] := fun h => hB ((westStackSort_empty_iff B hNB).mp h)
    rw [List.getLast?_append,List.getLast?_eq_some_getLast HN]
    rfl
  constructor
  · intro h
    obtain ⟨z,hz,hcap⟩ := stable_last_max h
    have hz' := (hLast _).mp hz
    have hMem : z ∈ westStackSort B := by
      obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz'
      simp [hl]
    refine ⟨z,(westStackSort_mem B hNB _).mp hMem,?_⟩
    exact fun x hx => hcap x (H.mem_iff.mpr hx)
  · rintro ⟨z,hz,hcap⟩
    have hcapB : Caps B z := fun x hx => hcap _ (List.mem_append_right _ hx)
    apply stable_of_last_max hN' ((hLast _).mpr (westStackSort_last_max hNB hz hcapB))
    exact fun x hx => hcap _ (H.mem_iff.mp hx)

theorem take_caps_two_stable_iff {w : List ℕ} (hN : w.Nodup) (hL : 3 ≤ w.length) :
    ((westPreFlush w).length+2 = w.length ∧ StableEnd (westPreFlush w)) ↔
    ∃ (A B : List ℕ) (a b : ℕ), w = A ++ a :: (B ++ [b]) ∧ Caps w a ∧ Caps B b ∧
      (B = [] ∨ ∃ z ∈ B, Caps (A++B) z) := by
  constructor
  · rintro ⟨he,hs⟩
    obtain ⟨A,B,a,b,hW,hA,hB,hP⟩ := westPreFlush_loss_two_shape hN he
    refine ⟨A,B,a,b,hW,hA,hB,?_⟩
    by_cases h0 : B = []
    · exact Or.inl h0
    · have hAB : (A++B).Nodup :=
        ((List.sublist_append_left B [b]).cons a).append_left A |>.nodup (hW ▸ hN)
      rw [hP] at hs
      exact Or.inr ((stable_sort_append_nonempty hAB h0).mp hs)
  · rintro ⟨A,B,a,b,rfl,hA,hB,h⟩
    obtain ⟨he,hl⟩ := west_two_caps_eval A B a b hN hA hB
    refine ⟨hl,?_⟩
    rw [he]
    obtain rfl | ⟨z,hz,hcap⟩ := h
    · simp
      apply westStackSort_stable (List.nodup_append'.mp hN).1
      intro h; simp [h] at hL
    · have hAB : (A++B).Nodup := ((List.sublist_append_left B [b]).cons a).append_left A |>.nodup hN
      exact (stable_sort_append_nonempty hAB (fun h => by simp [h] at hz)).mpr ⟨z,hz,hcap⟩

#print axioms west_three_caps_eval
#print axioms take_caps_two_stable_iff
end KiwiLean.Wave56_7

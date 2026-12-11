import KiwiLean.WestDiagonal.WestStructuralFailure

namespace KiwiLean.Wave56_7

def omitKey (a : ℕ) (w : List ℕ) : List ℕ := w.filter (fun x => decide (x ≠ a))

theorem omitKey_mem {a x : ℕ} {w : List ℕ} :
    x ∈ omitKey a w ↔ x ∈ w ∧ x ≠ a := by simp [omitKey]

theorem sorted_dropLast_perm_omit {w : List ℕ} (hN : w.Nodup) {a : ℕ}
    (ha : a ∈ w) (hm : Caps w a) :
    (westStackSort w).dropLast.Perm (omitKey a w) := by
  have E := westStackSort_last_max hN ha hm
  have H := List.dropLast_append_getLast? (l:=westStackSort w) a (by simp [E])
  have hN' := (westStackSort_perm w hN).nodup_iff.mpr hN
  rw [← H] at hN'
  have HN := List.nodup_append'.mp hN'
  apply (List.perm_ext_iff_of_nodup HN.1 (hN.filter _)).mpr
  intro x
  have hM : x ∈ (westStackSort w).dropLast ++ [a] ↔ x ∈ w := by
    rw [H]
    exact westStackSort_mem w hN x
  simp only [List.mem_append,List.mem_singleton] at hM
  change x ∈ (westStackSort w).dropLast ↔ x ∈ omitKey a w
  rw [omitKey_mem]
  constructor
  · intro hx
    refine ⟨hM.mp (Or.inl hx),?_⟩
    rintro rfl
    exact HN.2.2 hx (by simp)
  · rintro ⟨hx,hn⟩
    rcases hM.mpr hx with hx | hx
    · exact hx
    · exact (hn hx).elim

theorem omit_pair_nodup {a b : ℕ} {A B : List ℕ} (hN : (A++B).Nodup) :
    (omitKey a A ++ omitKey b B).Nodup :=
  (List.filter_sublist.append List.filter_sublist).nodup hN

theorem west_preFlush_pair_len {A B : List ℕ} {a b : ℕ} (hN : (A++B).Nodup)
    (ha : a ∈ A) (hb : b ∈ B) (hA : Caps A a) (hB : Caps B b) (hba : b < a) :
    (westPreFlush (westStackSort A ++ westStackSort B)).length+2 =
      (westStackSort A ++ westStackSort B).length := by
  obtain ⟨hNA,hNB,_⟩ := List.nodup_append'.mp hN
  have hSNA := (westStackSort_perm A hNA).nodup_iff.mpr hNA
  have hSNB := (westStackSort_perm B hNB).nodup_iff.mpr hNB
  have H₁ := List.dropLast_append_getLast? (l:=westStackSort A) a (by simp [westStackSort_last_max hNA ha hA])
  have H₂ := List.dropLast_append_getLast? (l:=westStackSort B) b (by simp [westStackSort_last_max hNB hb hB])
  have HA := (List.nodup_append'.mp (H₁ ▸ hSNA)).1
  have HB := (List.nodup_append'.mp (H₂ ▸ hSNB)).1
  rw [westPreFlush_pair_sorted_blocks hN ha hb hA hB hba]
  simp only [List.length_append,(westStackSort_perm _ HA).length_eq,(westStackSort_perm _ HB).length_eq]
  have hE₁ := congrArg List.length H₁
  have hE₂ := congrArg List.length H₂
  simp only [List.length_append,List.length_cons,List.length_nil] at hE₁ hE₂
  omega

theorem west_preFlush_pair_after_iff {A B : List ℕ} {a b : ℕ} (hN : (A++B).Nodup)
    (ha : a ∈ A) (hb : b ∈ B) (hA : Caps A a) (hB : Caps B b) (hba : b < a) :
    StableEnd (westPreFlush (westStackSort A ++ westStackSort B)) ↔
      TailDominates (omitKey a A) (omitKey b B) := by
  obtain ⟨hNA,hNB,_⟩ := List.nodup_append'.mp hN
  have HP := sorted_dropLast_perm_omit hNA ha hA
  have HQ := sorted_dropLast_perm_omit hNB hb hB
  have hN' := (HP.append HQ).nodup_iff.mpr (omit_pair_nodup hN)
  rw [westPreFlush_pair_sorted_blocks hN ha hb hA hB hba,stable_sort_append hN',
    tailDominates_perm HP HQ]

def DoubleTwoCapShape (w : List ℕ) : Prop :=
  ∃ (A B : List ℕ) (a b u v : ℕ),
    w = A ++ a :: (B ++ [b]) ∧ Caps w a ∧ Caps B b ∧
      u ∈ A ∧ v ∈ B ∧ Caps A u ∧ Caps B v ∧ v < u ∧
      TailDominates (omitKey u A) (omitKey v B)

/-- The repeated two-leader case is determined by the two maxima of
the original blocks and the largest remaining label, not by their
internal permutation order. -/
theorem doubleTwoCapShape_iff {w : List ℕ} (hN : w.Nodup) :
    ((westPreFlush w).length+2 = w.length ∧
      (westPreFlush (westPreFlush w)).length+2 = (westPreFlush w).length ∧
      StableEnd (westPreFlush (westPreFlush w))) ↔ DoubleTwoCapShape w := by
  constructor
  · rintro ⟨hL,hL',hS⟩
    obtain ⟨A,B,a,b,hW,hA,hB,hP⟩ := westPreFlush_loss_two_shape hN hL
    have hAB : (A++B).Nodup :=
      ((List.sublist_append_left B [b]).cons a).append_left A |>.nodup (hW ▸ hN)
    have hP0 : westPreFlush w ≠ [] := by intro H; simp [H] at hL'
    have hNS : ¬ StableEnd (westPreFlush w) := fun h =>
      (by have H := h.loss_one (westPreFlush_nodup _ hN); omega)
    rw [hP] at hL' hS hNS hP0
    have hAN : A ≠ [] := by
      intro he
      subst A
      simp only [westStackSort_nil,List.nil_append] at hNS hP0
      have hB0 : B ≠ [] := fun h => hP0 (by simp [h])
      exact hNS (westStackSort_stable ((List.nodup_append'.mp hAB).2.1) hB0)
    have hBN : B ≠ [] := by
      intro he
      subst B
      simp only [westStackSort_nil,List.append_nil] at hNS
      exact hNS (westStackSort_stable ((List.nodup_append'.mp hAB).1) hAN)
    cases hMA : A.max? with
    | none => exact (hAN (List.max?_eq_none_iff.mp hMA)).elim
    | some u =>
      cases hMB : B.max? with
      | none => exact (hBN (List.max?_eq_none_iff.mp hMB)).elim
      | some v =>
        obtain ⟨hu,hCA⟩ := List.max?_eq_some_iff.mp hMA
        obtain ⟨hv,hCB⟩ := List.max?_eq_some_iff.mp hMB
        have hVU : v < u := by
          by_contra! hUV
          exact hNS ((stable_sort_append_nonempty hAB hBN).mpr ⟨v,hv,by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact (hCA _ hx).trans hUV
            · exact hCB _ hx⟩)
        exact ⟨A,B,a,b,u,v,hW,hA,hB,hu,hv,hCA,hCB,hVU,
          (west_preFlush_pair_after_iff hAB hu hv hCA hCB hVU).mp hS⟩
  · rintro ⟨A,B,a,b,u,v,rfl,hA,hB,hu,hv,hCA,hCB,hVU,hS⟩
    have hAB : (A++B).Nodup :=
      ((List.sublist_append_left B [b]).cons a).append_left A |>.nodup hN
    obtain ⟨hP,hL⟩ := west_two_caps_eval A B a b hN hA hB
    refine ⟨hL,?_⟩
    rw [hP]
    exact ⟨west_preFlush_pair_len hAB hu hv hCA hCB hVU,
      (west_preFlush_pair_after_iff hAB hu hv hCA hCB hVU).mpr hS⟩

#print axioms doubleTwoCapShape_iff
end KiwiLean.Wave56_7

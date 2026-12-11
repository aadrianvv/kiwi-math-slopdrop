import KiwiLean.WestDiagonal.WestNearSurvival

namespace KiwiLean.Wave56_7

def Caps (w : List ℕ) (a : ℕ) : Prop := ∀ b ∈ w, b ≤ a

theorem westPreFlush_stable_iff {w : List ℕ} (hN : w.Nodup) :
    (westPreFlush w).length+1 = w.length ↔ StableEnd w := by
  constructor
  · intro h
    have h0 : w ≠ [] := by intro e; simp [e] at h
    by_contra hn
    have H := loss_two_of_not_stable hN h0 hn
    omega
  · intro h
    exact h.loss_one hN

theorem stable_of_last_max {w : List ℕ} {a : ℕ} (hN : w.Nodup)
    (hl : w.getLast? = some a) (hm : Caps w a) : StableEnd w := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  exact ⟨l,a,rfl,fun ha => (List.nodup_append'.mp hN).2.2 ha (by simp),
    fun b hb => hm _ (List.mem_append_left _ hb)⟩

theorem stable_last_max {w : List ℕ} (h : StableEnd w) :
    ∃ a, w.getLast? = some a ∧ Caps w a := by
  obtain ⟨l,a,rfl,_,hm⟩ := h
  refine ⟨a,by simp,?_⟩
  intro b hb
  obtain hb | hb := List.mem_append.mp hb
  · exact hm b hb
  · exact le_of_eq (List.mem_singleton.mp hb)

theorem westStackSort_last_max {a : ℕ} {w : List ℕ} (hN : w.Nodup) (ha : a ∈ w) (hm : Caps w a) :
    (westStackSort w).getLast? = some a := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  have H := List.nodup_append'.mp hN
  rw [westStackSort_split l r a (fun h => H.2.2 h (by simp)) hm]
  simp

/-- Exactly two flushed leaders. The two remaining blocks are each
processed by one ordinary stack pass. -/
theorem westPreFlush_loss_two_shape {w : List ℕ} (hN : w.Nodup)
    (h : (westPreFlush w).length+2 = w.length) :
    ∃ (A B : List ℕ) (a b : ℕ), w = A ++ a :: (B ++ [b]) ∧ Caps w a ∧ Caps B b ∧
      westPreFlush w = westStackSort A ++ westStackSort B := by
  have h0 : w ≠ [] := by intro e; simp [e] at h
  obtain ⟨l,r,a,he,ha,hm,hl,hr⟩ := west_max_split_exists h0 hN
  have hm' : Caps (l ++ a :: r) a := he ▸ hm
  have hp : westPreFlush w = westStackSort l ++ westPreFlush r := by
    rw [he,westPreFlush_split l r a ha hm']
  have hlen : (westPreFlush r).length+1 = r.length := by
    rw [hp, List.length_append, (westStackSort_perm l hl).length_eq,he,
      List.length_append,List.length_cons] at h
    omega
  obtain ⟨B,b,hB,hb,hmb⟩ := (westPreFlush_stable_iff hr).mp hlen
  have hmb' : Caps (B ++ b :: []) b := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hmb x hx
    · exact le_of_eq (by simpa using hx)
  refine ⟨l,B,a,b,?_,hm,hmb,?_⟩
  · rw [he,hB]
  · rw [hp,hB,westPreFlush_split B [] b hb hmb']
    simp

/-- Exactly three flushed leaders. -/
theorem westPreFlush_loss_three_shape {w : List ℕ} (hN : w.Nodup)
    (h : (westPreFlush w).length+3 = w.length) :
    ∃ (A B C : List ℕ) (a b c : ℕ),
      w = A ++ a :: (B ++ b :: (C ++ [c])) ∧ Caps w a ∧ Caps (B ++ b :: (C ++ [c])) b ∧
        Caps C c ∧ westPreFlush w = westStackSort A ++ westStackSort B ++ westStackSort C := by
  have h0 : w ≠ [] := by intro e; simp [e] at h
  obtain ⟨l,r,a,he,ha,hm,hl,hr⟩ := west_max_split_exists h0 hN
  have hm' : Caps (l ++ a :: r) a := he ▸ hm
  have hp : westPreFlush w = westStackSort l ++ westPreFlush r := by
    rw [he,westPreFlush_split l r a ha hm']
  have hlen : (westPreFlush r).length+2 = r.length := by
    rw [hp, List.length_append, (westStackSort_perm l hl).length_eq,he,
      List.length_append,List.length_cons] at h
    omega
  obtain ⟨B,C,b,c,hR,hb,hc,hP⟩ := westPreFlush_loss_two_shape hr hlen
  refine ⟨l,B,C,a,b,c,?_,hm,hR ▸ hb,hc,?_⟩
  · rw [he,hR]
  · rw [hp,hP,List.append_assoc]

theorem westStackSort_empty_iff (w : List ℕ) (hN : w.Nodup) :
    westStackSort w = [] ↔ w = [] := by
  constructor
  · intro H
    have p := (westStackSort_perm w hN).length_eq
    rw [H] at p
    exact List.length_eq_zero_iff.mp p.symm
  · rintro rfl; simp

/-- If the second nonempty block has the larger maximum, the joining
of the two ordinary outputs is already stable. If its maximum is
smaller, the next unflushed pass discards the largest letter of each
separately. -/
theorem westPreFlush_pair_sorted_blocks {A B : List ℕ} {a b : ℕ}
    (hN : (A++B).Nodup) (ha : a ∈ A) (hb : b ∈ B) (hA : Caps A a) (hB : Caps B b)
    (hab : b < a) :
    westPreFlush (westStackSort A ++ westStackSort B) =
      westStackSort (westStackSort A).dropLast ++ westStackSort (westStackSort B).dropLast := by
  obtain ⟨hNA,hNB,_⟩ := List.nodup_append'.mp hN
  have eA := westStackSort_last_max hNA ha hA
  have eB := westStackSort_last_max hNB hb hB
  have HA := List.dropLast_append_getLast? (l:=westStackSort A) a (by simp [eA])
  have HB := List.dropLast_append_getLast? (l:=westStackSort B) b (by simp [eB])
  have hNA' := (westStackSort_perm A hNA).nodup_iff.mpr hNA
  have hNB' := (westStackSort_perm B hNB).nodup_iff.mpr hNB
  have hNoA : a ∉ (westStackSort A).dropLast :=
    fun h => (List.nodup_append'.mp (HA ▸ hNA')).2.2 h (by simp)
  have hNoB : b ∉ (westStackSort B).dropLast :=
    fun h => (List.nodup_append'.mp (HB ▸ hNB')).2.2 h (by simp)
  have hμ : Caps (westStackSort A ++ westStackSort B) a := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x ((westStackSort_mem A hNA x).mp hx)
    · exact (hB x ((westStackSort_mem B hNB x).mp hx)).trans hab.le
  have hμB : Caps (westStackSort B) b := fun x hx => hB x ((westStackSort_mem B hNB x).mp hx)
  conv_lhs => rw [← HA, List.append_assoc]; simp only [List.singleton_append]
  have E : (westStackSort A).dropLast ++ a :: westStackSort B = westStackSort A ++ westStackSort B := by
    calc _ = ((westStackSort A).dropLast ++ [a]) ++ westStackSort B := by simp [List.append_assoc]
         _ = _ := by rw [HA]
  have hμ' : Caps ((westStackSort A).dropLast ++ a :: westStackSort B) a := by rw [E]; exact hμ
  rw [westPreFlush_split _ _ _ hNoA hμ']
  conv_lhs => rw [← HB]
  have hμB' : Caps ((westStackSort B).dropLast ++ [b]) b := by rw [HB]; exact hμB
  rw [westPreFlush_split _ [] _ hNoB hμB']
  simp

#print axioms westPreFlush_loss_two_shape
#print axioms westPreFlush_loss_three_shape
#print axioms westPreFlush_pair_sorted_blocks
end KiwiLean.Wave56_7

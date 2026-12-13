import KiwiLean.P5a.ForestSplit

/-! A genuinely per-level capped traversal score. In contrast with
a cap on the total, this furnishes strictly ordered spatial bins. -/
namespace KiwiLean.P5a.Forest.Spread
noncomputable section

structure Packed (B w : ℕ) (f : List Tree) (s : List ℕ) : Prop where
  sel : Selection w f s
  slots : ∀ i, s.count i ≤ B
  cap : s.length ≤ B*w

variable {B a b w : ℕ} {f g : List Tree} {s t : List ℕ}

theorem Packed.concat (hs : Packed B a f s) (ht : Packed B b (generation a g) t) :
    Packed B (a+b) (f ++ g) (s ++ t.map (a + ·)) := by
  refine ⟨hs.sel.concat ht.sel,?_,?_⟩
  · intro i
    rw [List.count_append]
    rcases lt_or_ge i a with hi | hi
    · have hnot : i ∉ t.map (a + ·) := by
        intro h
        obtain ⟨j,_,hj⟩ := List.mem_map.mp h
        omega
      rw [List.count_eq_zero_of_not_mem hnot,add_zero]
      exact hs.slots i
    · have hnot : i ∉ s := fun h ↦ hi.not_gt (hs.sel.height i h)
      rw [List.count_eq_zero_of_not_mem hnot,zero_add]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [List.count_map_of_injective t (a + ·) (fun _ _ h ↦ Nat.add_left_cancel h)]
      exact ht.slots j
  · rw [List.length_append,List.length_map,Nat.mul_add]
    exact Nat.add_le_add hs.cap ht.cap

def packedLengths (B w : ℕ) (f : List Tree) : Set ℕ :=
  {n | ∃ s : List ℕ, Packed B w f s ∧ s.length = n}

def best (B w : ℕ) (f : List Tree) : ℕ := sSup (packedLengths B w f)

theorem bounded (B w : ℕ) (f : List Tree) : BddAbove (packedLengths B w f) := by
  refine ⟨B*w,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact hs.cap

theorem Packed.le_best (hs : Packed B w f s) : s.length ≤ best B w f :=
  le_csSup (bounded B w f) ⟨s,hs,rfl⟩

theorem attained (B w : ℕ) (f : List Tree) : ∃ s, Packed B w f s ∧ s.length = best B w f := by
  have hn : (packedLengths B w f).Nonempty :=
    ⟨0,[],⟨⟨by simp,by simp,by simp⟩,by simp,by simp⟩,rfl⟩
  exact Nat.sSup_mem hn (bounded B w f)

theorem upper (B w : ℕ) (f : List Tree) : best B w f ≤ B*w := by
  obtain ⟨s,hs,h⟩ := attained B w f
  exact h.ge.trans hs.cap

@[simp] theorem best_empty (B w : ℕ) : best B w [] = 0 := by
  obtain ⟨s,hs,h⟩ := attained B w []
  simpa [preorder] using h.ge.trans hs.sel.order.length_le

theorem best_concat (B a b : ℕ) (f g : List Tree) :
    best B a f + best B b (generation a g) ≤ best B (a+b) (f ++ g) := by
  obtain ⟨s,hs,he⟩ := attained B a f
  obtain ⟨t,ht,ht'⟩ := attained B b (generation a g)
  simpa only [List.length_append,List.length_map,he,ht'] using (hs.concat ht).le_best

theorem graft_le (B a : ℕ) (f g : List Tree) :
    best B a f ≤ best B a (graft a f g) := by
  obtain ⟨s,hs,he⟩ := attained B a f
  have hx : s.filter (· < a) = s :=
    List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (hs.sel.height i hi)
  have ho := hs.sel.order.filter (· < a)
  rw [hx,← preorder_graft a f g] at ho
  exact he.ge.trans (Packed.le_best ⟨⟨ho.trans List.filter_sublist,hs.sel.sorted,hs.sel.height⟩,
    hs.slots,hs.cap⟩)

theorem best_roots (B : ℕ) (f : List Tree) (h : f.length ≤ B) :
    f.length ≤ best B 1 f := by
  have hh : Packed B 1 f (List.replicate f.length 0) := by
    refine ⟨root_selection (by decide) f,fun i ↦ ?_,by simpa using h⟩
    by_cases hi : i = 0
    · simpa [hi] using h
    · simp [List.count_eq_zero_of_not_mem (show i ∉ List.replicate f.length 0 by simp [hi])]
  simpa using hh.le_best

theorem best_step (B a : ℕ) (f : List Tree) :
    min B f.length + best B a (children (f.drop B)) ≤ best B (a+1) f := by
  have hh := best_roots B (f.take B) (by rw [List.length_take]; exact min_le_left _ _)
  have hc := (Nat.add_le_add_right hh _).trans (best_concat B 1 a (f.take B) (f.drop B))
  rwa [List.take_append_drop,List.length_take,Nat.add_comm 1 a] at hc

#print axioms best_step
end
end KiwiLean.P5a.Forest.Spread
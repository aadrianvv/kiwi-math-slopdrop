import KiwiLean.WestDiagonal.WestThreeCapsRanked

namespace KiwiLean.Wave56_7

def DoubleCapsRanked (w : List Nat) (M a b c e : Nat) : Prop :=
  ∃ (A B : List Nat) (d u : Nat),
    w = A++M::(B++[d]) ∧ (u=a ∧ d=b ∨ u=b ∧ d=a) ∧ u∈A ∧ c∈B ∧ e∈B

def ThirdLast (w : List Nat) (m : Nat) : Prop :=
  ∃ (A : List Nat) (d e : Nat), w = A++[m,d,e]

theorem doubleCapsRanked_of_shape {w : List Nat} {M a b c e : Nat}
    (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c,e]) (h : DoubleTwoCapShape w) :
    ThirdLast w M ∨ DoubleCapsRanked w M a b c e := by
  obtain ⟨A,B,m,d,u,v,hW,hm,hd,hu,hv,huC,hvC,hvu,hTail⟩ := h
  have em : m=M := le_antisymm (hT.caps _ (by simp [hW])) (hm _ (hT.mem (by simp)))
  subst m
  rcases hTail with ⟨he,_⟩ | ⟨z,hz,hCZ⟩
  · have hb : ∀ x ∈ B, x=v := by
      intro x hx
      by_contra H
      have hh := omitKey_mem.mpr ⟨hx,H⟩
      simp [he] at hh
    have HN := (List.nodup_append'.mp (List.nodup_cons.mp
      (List.nodup_append'.mp (hW ▸ hN)).2.1).2).1
    have hB : B=[v] := by
      have HP := List.perm_ext_iff_of_nodup HN (List.nodup_singleton v)
      exact List.perm_singleton.mp (HP.mpr (fun x => ⟨fun h => by simp [hb x h],fun h => by obtain rfl := List.mem_singleton.mp h; exact hv⟩))
    exact Or.inl ⟨A,v,d,by simpa [hB] using hW⟩
  · obtain ⟨hzB,hzv⟩ := omitKey_mem.mp hz
    have HN := List.nodup_append'.mp (hW ▸ hN)
    have HM := List.nodup_cons.mp HN.2.1
    have HB := List.nodup_append'.mp HM.2
    have hzd : v < d := by
      apply lt_of_le_of_ne (hd _ hv)
      rintro rfl
      exact HB.2.2 hv (by simp)
    have hzv' : z < v := lt_of_le_of_ne (hvC _ hzB) hzv
    have huM : u < M := by
      apply lt_of_le_of_ne (hm _ (by simp [hW,hu]))
      rintro rfl
      exact HN.2.2 hu (by simp)
    have hdM : d < M := by
      apply lt_of_le_of_ne (hm _ (by simp [hW]))
      rintro rfl
      exact HM.1 (by simp)
    have hdu : d ≠ u := by
      rintro rfl
      exact HN.2.2 hu (by simp)
    have eh : TopPrefix w [M,max u d,min u d,v,z] := by
      have E : min u d < max u d := by omega
      have E₁ : v < min u d := by omega
      have E₂ : max u d < M := by omega
      apply TopPrefix.of_dominant hN
      · simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false]
        grind
      · intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · simp [hW]
        · rcases le_total u d with H | H
          · simp [max_eq_right H,hW]
          · simp [max_eq_left H,hW,hu]
        · rcases le_total u d with H | H
          · simp [min_eq_left H,hW,hu]
          · simp [min_eq_right H,hW]
        · simp [hW,hv]
        · simp [hW,hzB]
      · intro x hx hNo t ht
        have hM : x≠M := fun e => hNo (by simp [e])
        have hv' : x≠v := fun e => hNo (by simp [e])
        have hz' : x≠z := fun e => hNo (by simp [e])
        have hu' : x≠u := by
          intro e
          apply hNo
          by_cases H : d ≤ u
          · simp [e,max_eq_left H]
          · simp [e,min_eq_left (show u≤d by omega)]
        have hd' : x≠d := by
          intro e
          apply hNo
          by_cases H : u ≤ d
          · simp [e,max_eq_right H]
          · simp [e,min_eq_right (show d≤u by omega)]
        have hX : x ∈ A++B := by simpa [hW,List.mem_append,hM,hd'] using hx
        have hY : x ∈ omitKey u A ++ omitKey v B := by
          obtain hx | hx := List.mem_append.mp hX
          · exact List.mem_append_left _ (omitKey_mem.mpr ⟨hx,hu'⟩)
          · exact List.mem_append_right _ (omitKey_mem.mpr ⟨hx,hv'⟩)
        have H := hCZ _ hY
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
    have he := eh.unique hT rfl
    simp only [List.cons.injEq,true_and,and_true] at he
    obtain ⟨hMax,hMin,rfl,rfl⟩ := he
    exact Or.inr ⟨A,B,d,u,hW,by omega,hu,hv,hzB⟩

#print axioms doubleCapsRanked_of_shape
end KiwiLean.Wave56_7

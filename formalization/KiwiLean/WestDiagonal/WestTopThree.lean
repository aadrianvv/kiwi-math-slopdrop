import KiwiLean.WestDiagonal.WestFiniteShapes

namespace KiwiLean.Wave56_7

def TopThree (w : List Nat) (M a b : Nat) : Prop :=
  M ∈ w ∧ a ∈ w ∧ b ∈ w ∧ b < a ∧ a < M ∧
  ∀ x ∈ w, x ≠ M → x ≠ a → x ≠ b → x < b

def BeforeKey (w : List Nat) (a b : Nat) : Prop :=
  ∃ A B, w = A ++ a :: B ∧ b ∈ B

theorem TopThree.caps {w : List Nat} {M a b : Nat} (h : TopThree w M a b) :
    Caps w M := by
  intro x hx
  by_cases e₁ : x = M
  · omega
  by_cases e₂ : x = a
  · have := h.2.2.2.2.1
    omega
  by_cases e₃ : x = b
  · have := h.2.2.2.1
    have := h.2.2.2.2.1
    omega
  · have := h.2.2.2.2.2 x hx e₁ e₂ e₃
    have := h.2.2.2.1
    have := h.2.2.2.2.1
    omega

theorem top_three_two_cap {w : List Nat} {M a b : Nat}
    (hN : w.Nodup) (h : TopThree w M a b) :
    TwoCapShape w ↔
      (∃ (A : List Nat) (d : Nat), w = A ++ [M,d]) ∨
      (w.getLast? = some a ∧ BeforeKey w M b) := by
  have mba := h.2.2.2.1
  have maM := h.2.2.2.2.1
  have mM := h.caps
  constructor
  · rintro ⟨A,B,m,d,hW,hm,hd,hdom⟩
    have eM : m = M :=
      le_antisymm (mM m (by simp [hW])) (hm M h.1)
    subst m
    rcases hdom with ⟨rfl,_⟩ | ⟨z,hz,hcap⟩
    · exact Or.inl ⟨A,d,hW⟩
    · have hNd := List.nodup_append'.mp (hW ▸ hN)
      have hd' := List.nodup_append'.mp (List.nodup_cons.mp hNd.2.1).2
      have hdnot : d ∉ A++B := by
        intro hh
        obtain hh | hh := List.mem_append.mp hh
        · exact hNd.2.2 hh (by simp)
        · exact hd'.2.2 hh (by simp)
      have mnot : M ∉ A++B := by
        intro hh
        obtain hh | hh := List.mem_append.mp hh
        · exact hNd.2.2 hh (by simp)
        · exact (List.nodup_cons.mp hNd.2.1).1 (List.mem_append_left _ hh)
      have hdz : z < d := lt_of_le_of_ne (hd z hz) (by
        rintro rfl
        exact hdnot (List.mem_append_right _ hz))
      have ht (x : Nat) (hx : x ∈ w) (hm' : x ≠ M) (hd' : x ≠ d) : x ∈ A++B := by
        rw [hW] at hx
        simpa [List.mem_append,List.mem_cons,hm',hd'] using hx
      have ed : d = a := by
        by_contra ha
        have := hcap a (ht a h.2.1 (by omega) (Ne.symm ha))
        have hdM : d ≠ M := by
          intro hh
          exact (List.nodup_cons.mp hNd.2.1).1 (by simp [hh])
        by_cases hdb : d = b
        · omega
        · have := h.2.2.2.2.2 d (by simp [hW]) hdM ha hdb
          omega
      subst d
      have ez : z = b := by
        have hbz := hcap b (ht b h.2.2.1 (by omega) (by omega))
        by_contra hzb
        have := h.2.2.2.2.2 z (by rw [hW]; simp [hz]) (by omega) (by omega) hzb
        omega
      subst z
      refine Or.inr ⟨?_,⟨A,B++[a],hW,List.mem_append_left _ hz⟩⟩
      have F : (M :: (B ++ [a])).getLast? = some a :=
        List.getLast?_eq_some_iff.mpr ⟨M::B,rfl⟩
      simp [hW,List.getLast?_append,F]
  · rintro (⟨A,d,rfl⟩ | ⟨hL,⟨A,B,hW,hb⟩⟩)
    · refine ⟨A,[],M,d,rfl,mM,by simp [Caps],Or.inl ⟨rfl,?_⟩⟩
      intro hA
      subst A
      have ha := h.2.1
      have hb := h.2.2.1
      simp at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    · have hb0 : B ≠ [] := fun he => by simp [he] at hb
      have hLast : B.getLast? = some a := by
        rw [hW,List.getLast?_append] at hL
        cases B with
        | nil => contradiction
        | cons z B =>
          rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (List.cons_ne_nil z B)] at hL
          simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil z B)] using hL
      obtain ⟨C,rfl⟩ := List.getLast?_eq_some_iff.mp hLast
      have hbC : b ∈ C := by simpa [ne_of_lt mba] using hb
      refine ⟨A,C,M,a,hW,mM,?_,Or.inr ⟨b,hbC,?_⟩⟩
      · intro x hx
        have hxw : x ∈ w := by simp [hW,hx]
        have hxM : x ≠ M := by
          rintro rfl
          exact (List.nodup_cons.mp (List.nodup_append'.mp (hW ▸ hN)).2.1).1
            (List.mem_append_left _ hx)
        by_cases hxa : x = a
        · omega
        by_cases hxb : x = b
        · omega
        have := h.2.2.2.2.2 x hxw hxM hxa hxb
        omega
      · intro x hx
        have hN' := List.nodup_append'.mp (hW ▸ hN)
        have hC := List.nodup_cons.mp hN'.2.1
        obtain hXA | hXC := List.mem_append.mp hx
        all_goals
          have hxw : x ∈ w := by
            rw [hW]
            rcases List.mem_append.mp hx with ha | hc
            · exact List.mem_append_left _ ha
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
          have hxM : x ≠ M := by
            rintro rfl
            first | exact hN'.2.2 hXA (by simp) | exact hC.1 (List.mem_append_left _ hXC)
          have hxa : x ≠ a := by
            rintro rfl
            first | exact hN'.2.2 hXA (by simp) |
              exact (List.nodup_append'.mp hC.2).2.2 hXC (by simp)
          by_cases hxb : x = b
          · omega
          have := h.2.2.2.2.2 x hxw hxM hxa hxb
          omega

#print axioms top_three_two_cap
end KiwiLean.Wave56_7

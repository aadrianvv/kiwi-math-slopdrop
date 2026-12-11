import KiwiLean.WestDiagonal.WestPositionPatterns

namespace KiwiLean.Wave56_7
set_option maxHeartbeats 1500000

theorem suffix_two_iff {w : List Nat} {a d : Nat} :
    [a,d] <:+ w ↔ w.reverse[0]?=some d ∧ w.reverse[1]?=some a := by
  constructor
  · intro h
    obtain ⟨L,rfl⟩ := List.suffix_iff_exists_eq_append.mp h
    simp [List.reverse_append]
  · intro h
    have E : w.reverse.reverse = w := List.reverse_reverse _
    cases H : w.reverse with
    | nil => simp [H] at h
    | cons x L =>
      cases L with
      | nil => simp [H] at h
      | cons y L =>
        have h' : x=d ∧ y=a := by simpa [H] using h
        obtain ⟨rfl,rfl⟩ := h'
        refine List.suffix_iff_exists_eq_append.mpr ⟨L.reverse,?_⟩
        rw [← E,H]
        simp [List.reverse_cons,List.append_assoc]

theorem penultimate_iff {w : List Nat} {m : Nat} :
    (∃ (A : List Nat) (d : Nat), w=A++[m,d]) ↔ w.reverse[1]?=some m := by
  constructor
  · rintro ⟨A,d,rfl⟩
    simp [List.reverse_append]
  · intro h
    cases H : w.reverse with
    | nil => simp [H] at h
    | cons x L =>
      cases L with
      | nil => simp [H] at h
      | cons y L =>
        have hy : y=m := by simpa [H] using h
        obtain ⟨A,hA⟩ := List.suffix_iff_exists_eq_append.mp
          (suffix_two_iff.mpr ⟨by simp [H],h⟩ : [m,x] <:+ w)
        exact ⟨A,x,hA⟩

theorem thirdLast_iff {w : List Nat} {m : Nat} :
    ThirdLast w m ↔ w.reverse[2]?=some m := by
  constructor
  · rintro ⟨A,d,e,rfl⟩
    simp [List.reverse_append]
  · intro h
    have E : w.reverse.reverse = w := List.reverse_reverse _
    cases H : w.reverse with
    | nil => simp [H] at h
    | cons x L =>
      cases L with
      | nil => simp [H] at h
      | cons y L =>
        cases L with
        | nil => simp [H] at h
        | cons z L =>
          have he : z=m := by simpa [H] using h
          subst z
          refine ⟨L.reverse,y,x,?_⟩
          rw [← E,H]
          simp [List.reverse_cons,List.append_assoc]

/-- Short rules for excess two, literally in terms of comparisons among
the last three entries and the five distinguished keys. -/
theorem cutoffShape_eq_two_positions {w : List Nat} {k M a b c e : Nat}
    (hk : 3≤k) (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c,e]) (hL : w.length=k+3) :
    CutoffShape k w ↔
      (w.getLast?=some M) ∨ (w.reverse[1]?=some M) ∨
      (w.getLast?=some a ∧ BeforeKey w M b) ∨
      (w.reverse[2]?=some M) ∨
      (∃ d, w.reverse[0]?=some d ∧ w.reverse[1]?=some a ∧ BeforeKey w M (if d=b then c else b)) ∨
      (w.getLast?=some b ∧ BeforeKey w M a ∧ BeforeKey w a c) ∨
      (((w.getLast?=some a ∧ BeforeKey w b M) ∨ (w.getLast?=some b ∧ BeforeKey w a M)) ∧
        BeforeKey w M c ∧ BeforeKey w M e) := by
  have ⟨ec,cb,ba,aM⟩ := top_five_order hT
  have H (d : Nat) :
      (∃ A B, w=A++M::(B++[a,d]) ∧ (if d=b then c else b)∈B) ↔
        w.reverse[0]?=some d ∧ w.reverse[1]?=some a ∧ BeforeKey w M (if d=b then c else b) := by
    have ha' : (if d=b then c else b)≠a := by split <;> omega
    have hd' : (if d=b then c else b)≠d := by split <;> omega
    rw [suffix_pair_after_iff hN ha' hd',suffix_two_iff]
    exact and_assoc
  have He :
      (∃ (A B : List Nat) (d : Nat), w = A ++ M :: (B ++ [a,d]) ∧ (if d=b then c else b) ∈ B) ↔
        (∃ d, w.reverse[0]?=some d ∧ w.reverse[1]?=some a ∧ BeforeKey w M (if d=b then c else b)) := by
    constructor
    · rintro ⟨A,B,d,hW,hg⟩
      exact ⟨d,(H d).mp ⟨A,B,hW,hg⟩⟩
    · rintro ⟨d,hd⟩
      obtain ⟨A,B,hW,hg⟩ := (H d).mpr hd
      exact ⟨A,B,d,hW,hg⟩
  have Hx : (∃ (A : List Nat) (d e : Nat), w = A++[M,d,e] ∧ e<d) →
      w.reverse[2]?=some M := by
    rintro ⟨A,d,e,rfl,_⟩
    simp [List.reverse_append]
  have HLast := triple_before_last_iff (M:=M) (a:=a) (b:=b) (c:=c) hN (by omega) (by omega) (by omega)
  have hc := cutoffShape_eq_two hk hN hT hL
  have hd := double_position_iff hN hT
  constructor
  · intro h
    rcases hc.mp h with h | (h | h) | (h | h | h) | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (penultimate_iff.mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Hx h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (He.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HLast.mp h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (thirdLast_iff.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hd.mp h))))))
  · intro h
    apply hc.mpr
    rcases h with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl (penultimate_iff.mpr h)))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (thirdLast_iff.mpr h))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (He.mpr h)))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (HLast.mpr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hd.mpr h))))

#print axioms cutoffShape_eq_two_positions
end KiwiLean.Wave56_7

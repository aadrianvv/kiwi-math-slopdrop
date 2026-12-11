import KiwiLean.WestDiagonal.WestDoubleReverse
import KiwiLean.WestDiagonal.WestTopThree

namespace KiwiLean.Wave56_7

theorem topPrefix_three_iff {w : List Nat} {M a b : Nat}
    (h : TopPrefix w [M,a,b]) : TopThree w M a b := by
  have K := List.pairwise_cons.mp h.1
  have L := List.pairwise_cons.mp K.2
  refine ⟨h.mem (by simp),h.mem (by simp),h.mem (by simp),L.1 b (by simp),K.1 a (by simp),?_⟩
  intro x hx hm ha hb
  exact h.lt_of_not_mem hx (by simp [hm,ha,hb]) (by simp)

theorem stableEnd_iff_top_last {w : List Nat} {M : Nat}
    (hN : w.Nodup) (hM : TopPrefix w [M]) :
    StableEnd w ↔ w.getLast? = some M := by
  refine ⟨?_,fun h => stable_of_last_max hN h hM.caps⟩
  intro h
  obtain ⟨a,ha,hcap⟩ := stable_last_max h
  have haM : a = M := by
    have ham : a ∈ w := by obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp ha; simp [hl]
    exact le_antisymm (hM.caps _ ham) (hcap _ (hM.mem (by simp)))
  simpa [haM] using ha

theorem omitKey_nonempty_of_length {A : List Nat} {u : Nat}
    (hN : A.Nodup) (hl : 2 ≤ A.length) :
    omitKey u A ≠ [] := by
  intro h0
  have H (x : Nat) (hx : x ∈ A) : x = u := by
    by_contra hn
    have H := omitKey_mem.mpr ⟨hx,hn⟩
    simp [h0] at H
  obtain _ | ⟨a,A⟩ := A
  · simp at hl
  obtain _ | ⟨b,A⟩ := A
  · simp at hl
  · have ea := H a (by simp)
    have eb := H b (by simp)
    exact (List.nodup_cons.mp hN).1 (by simp [ea,eb])

/-- The suffix whose third-last entry is the maximum is always a
failure at excess two; the remaining two entries may have either order. -/
theorem thirdLast_cutoffShape {w : List Nat} {k M : Nat}
    (hk : 3≤k) (hw : w.length=k+3) (hN : w.Nodup) (hM : TopPrefix w [M])
    (h : ThirdLast w M) : CutoffShape k w := by
  obtain ⟨A,v,d,hW⟩ := h
  have hL : A.length=k := by rw [hW] at hw; simpa using hw
  have hA : A≠[] := by intro h; simp [h] at hL; omega
  by_cases hv : d < v
  · refine Or.inr (Or.inr (Or.inl ⟨hw,A,[],[],M,v,d,hW,hM.caps,?_,
      by simp [Caps],Or.inl ⟨rfl,Or.inl ⟨rfl,hA⟩⟩⟩))
    intro x hx
    simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · have hV : Caps [v] d := by intros x hx; have := List.mem_singleton.mp hx; omega
    by_cases hDom : Caps (A++[v]) v
    · exact Or.inr (Or.inl ⟨by omega,A,[v],M,d,hW,hM.caps,hV,Or.inr ⟨v,by simp,hDom⟩⟩)
    · cases hMax : A.max? with
      | none => exact (hA (List.max?_eq_none_iff.mp hMax)).elim
      | some u =>
        obtain ⟨hu,huC⟩ := List.max?_eq_some_iff.mp hMax
        have hVU : v<u := by
          by_contra! h
          apply hDom
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact (huC x hx).trans h
          · exact le_of_eq (List.mem_singleton.mp hx)
        have hA' := omitKey_nonempty_of_length (List.nodup_append'.mp (hW ▸ hN)).1 (u:=u) (by omega)
        refine Or.inr (Or.inr (Or.inr ⟨hw,A,[v],M,d,u,v,hW,hM.caps,hV,hu,by simp,huC,?_,hVU,
          Or.inl ⟨by simp [omitKey],hA'⟩⟩))
        intro x hx
        exact le_of_eq (List.mem_singleton.mp hx)

theorem cutoffShape_eq_zero {w : List Nat} {k M : Nat}
    (hN : w.Nodup) (hM : TopPrefix w [M]) (h : w.length=k+1) :
    CutoffShape k w ↔ w.getLast? = some M := by
  have H : ¬ k+2 ≤ w.length := by omega
  have H' : w.length ≠ k+3 := by omega
  simp [CutoffShape,H,H',show k<w.length by omega,stableEnd_iff_top_last hN hM]

theorem cutoffShape_eq_one {w : List Nat} {k M a b : Nat}
    (hN : w.Nodup) (hT : TopPrefix w [M,a,b]) (h : w.length=k+2) :
    CutoffShape k w ↔ (w.getLast?=some M) ∨
      (∃ (A : List Nat) (d : Nat), w=A++[M,d]) ∨ (w.getLast?=some a ∧ BeforeKey w M b) := by
  have H : w.length ≠ k+3 := by omega
  have hM : TopPrefix w [M] := hT.truncate (L:=[M]) (R:=[a,b])
  simp [CutoffShape,H,show k<w.length by omega,show k+2≤w.length by omega,
    stableEnd_iff_top_last hN hM,top_three_two_cap hN (topPrefix_three_iff hT)]

theorem cutoffShape_eq_two {w : List Nat} {k M a b c e : Nat}
    (hk : 3≤k) (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c,e]) (hL : w.length=k+3) :
    CutoffShape k w ↔
      (w.getLast? = some M) ∨
      ((∃ (A : List Nat) (d : Nat), w=A++[M,d]) ∨ (w.getLast?=some a ∧ BeforeKey w M b)) ∨
      ThreeCapsRanked w M a b c ∨ ThirdLast w M ∨ DoubleCapsRanked w M a b c e := by
  have hM : TopPrefix w [M] := hT.truncate (L:=[M]) (R:=[a,b,c,e])
  have h₃ : TopPrefix w [M,a,b] := hT.truncate (L:=[M,a,b]) (R:=[c,e])
  have h₄ : TopPrefix w [M,a,b,c] := hT.truncate (L:=[M,a,b,c]) (R:=[e])
  have E := stableEnd_iff_top_last hN hM
  have G := top_three_two_cap hN (topPrefix_three_iff h₃)
  have J := threeCaps_ranked_iff hN h₄
  constructor
  · intro h
    rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl (E.mp h)
    · exact Or.inr (Or.inl (G.mp h))
    · exact Or.inr (Or.inr (Or.inl (J.mp h)))
    · exact Or.inr (Or.inr (Or.inr (doubleCapsRanked_of_shape hN hT h)))
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl ⟨by omega,E.mpr h⟩
    · exact Or.inr (Or.inl ⟨by omega,G.mpr h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hL,J.mpr h⟩))
    · exact thirdLast_cutoffShape hk hL hN hM h
    · exact Or.inr (Or.inr (Or.inr ⟨hL,doubleCapsShape_of_ranked hN hT h⟩))

#print axioms cutoffShape_eq_two
end KiwiLean.Wave56_7

import KiwiLean.WestDiagonal.WestTopPrefix

namespace KiwiLean.Wave56_7

def ThreeCapsRanked (w : List Nat) (M a b c : Nat) : Prop :=
  (∃ (A : List Nat) (d e : Nat), w = A++[M,d,e] ∧ e < d) ∨
  (∃ (A B : List Nat) (d : Nat), w = A ++ M :: (B ++ [a,d]) ∧ (if d=b then c else b) ∈ B) ∨
  (∃ (A B C : List Nat), w = A ++ M :: (B ++ a :: (C ++ [b])) ∧ c ∈ C)

theorem ranked_four_order {w : List Nat} {M a b c : Nat}
    (h : TopPrefix w [M,a,b,c]) : c < b ∧ b < a ∧ a < M := by
  have K := h.1
  have H := List.pairwise_cons.mp K
  have H' := List.pairwise_cons.mp H.2
  exact ⟨(List.pairwise_cons.mp H'.2).1 c (by simp),H'.1 b (by simp),H.1 a (by simp)⟩

/-- With a nonempty last block the three leaders and that block's
dominating survivor are the four largest keys in order. -/
theorem threeCaps_top_four_of_last {w : List Nat} {A B C : List Nat} {m a b z : Nat}
    (hN : w.Nodup) (hW : w = A ++ m :: (B ++ a :: (C ++ [b])))
    (hm : Caps w m) (ha : Caps (B ++ a :: (C ++ [b])) a)
    (hb : Caps C b) (hz : z ∈ C) (hMax : Caps (A++B++C) z) :
    TopPrefix w [m,a,b,z] := by
  have N := List.nodup_cons.mp (List.nodup_append'.mp (hW ▸ hN)).2.1
  have N' := List.nodup_cons.mp (List.nodup_append'.mp N.2).2.1
  have had : a < m := by
    refine lt_of_le_of_ne (hm _ (by simp [hW])) ?_
    rintro rfl
    exact N.1 (by simp)
  have hba : b < a := by
    refine lt_of_le_of_ne (ha _ (by simp)) ?_
    rintro rfl
    exact N'.1 (by simp)
  have hzb : z < b := by
    refine lt_of_le_of_ne (hb _ hz) ?_
    rintro rfl
    exact (List.nodup_append'.mp N'.2).2.2 hz (by simp)
  apply TopPrefix.of_dominant hN
  · simp [had,hba,hzb,lt_trans hba had,lt_trans hzb hba,lt_trans hzb (lt_trans hba had)]
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [hW,hz]
  · intro x hx hn t ht
    have hxM : x ≠ m := fun e => hn (by simp [e])
    have hxa : x ≠ a := fun e => hn (by simp [e])
    have hxb : x ≠ b := fun e => hn (by simp [e])
    have hxz : x ≠ z := fun e => hn (by simp [e])
    rw [hW] at hx
    have hX : x ∈ A++B++C := by simpa [List.mem_append,hxM,hxa,hxb,or_assoc] using hx
    have H := hMax x hX
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> omega

theorem threeCaps_rank_two_of_middle {w : List Nat} {A B : List Nat} {m p d z : Nat}
    (hN : w.Nodup) (hW : w = A ++ m :: (B ++ [p,d]))
    (hm : Caps w m) (hp : Caps (B++[p,d]) p)
    (hz : z ∈ B) (hMax : Caps (A++B) z) :
    TopPrefix w [m,p] := by
  have N := List.nodup_cons.mp (List.nodup_append'.mp (hW ▸ hN)).2.1
  have N' := List.nodup_append'.mp N.2
  have hpm : p < m := by
    refine lt_of_le_of_ne (hm _ (by simp [hW])) ?_
    rintro rfl
    exact N.1 (by simp)
  have hdp : d < p := by
    refine lt_of_le_of_ne (hp _ (by simp)) ?_
    rintro rfl
    simpa using N'.2.1
  have hzp : z < p := by
    refine lt_of_le_of_ne (hp _ (by simp [hz])) ?_
    rintro rfl
    exact N'.2.2 hz (by simp)
  apply TopPrefix.of_dominant hN
  · simp [hpm]
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl <;> simp [hW]
  · intro x hx hn t ht
    have hxM : x ≠ m := fun e => hn (by simp [e])
    have hxp : x ≠ p := fun e => hn (by simp [e])
    have hX : x ∈ A++B ∨ x=d := by
      rw [hW] at hx
      simpa [List.mem_append,hxM,hxp,or_assoc] using hx
    have H : x < p := by
      rcases hX with hX | rfl
      · exact lt_of_le_of_lt (hMax _ hX) hzp
      · exact hdp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl <;> omega

theorem TopPrefix.two_of_four {w : List Nat} {M a b c : Nat}
    (h : TopPrefix w [M,a,b,c]) : TopPrefix w [M,a] := by
  obtain ⟨hO,R,hE,hC⟩ := h
  have ⟨hcb,hba,haM⟩ := ranked_four_order (show TopPrefix w [M,a,b,c] from ⟨hO,R,hE,hC⟩)
  refine ⟨by simp [haM],b::c::R,hE,?_⟩
  intro x hx t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases ht with rfl | rfl <;> omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · rcases ht with rfl | rfl <;> omega
    · exact hC _ hx _ (by rcases ht with rfl | rfl <;> simp)

theorem top_four_omit_last_max {w R : List Nat} {M a b c d : Nat}
    (h : TopPrefix w [M,a,b,c])
    (hR : ∀ x, x ∈ R ↔ x ∈ w ∧ x ≠ M ∧ x ≠ a ∧ x ≠ d) :
    let q := if d=b then c else b
    q ∈ R ∧ Caps R q := by
  have ⟨hcb,hba,haM⟩ := ranked_four_order h
  dsimp
  by_cases hd : d=b
  · subst d
    simp only [ite_true]
    refine ⟨(hR _).mpr ⟨h.mem (by simp),by omega,by omega,by omega⟩,?_⟩
    intro x hx
    obtain ⟨hw,hM,ha,hb⟩ := (hR _).mp hx
    by_cases hc : x=c
    · omega
    · exact (h.lt_of_not_mem hw (by simp [hM,ha,hb,hc]) (by simp)).le
  · simp only [ite_eq_right hd]
    refine ⟨(hR _).mpr ⟨h.mem (by simp),by omega,by omega,Ne.symm hd⟩,?_⟩
    intro x hx
    obtain ⟨hw,hM,ha,hd'⟩ := (hR _).mp hx
    by_cases hb : x=b
    · omega
    by_cases hc : x=c
    · omega
    exact (h.lt_of_not_mem hw (by simp [hM,ha,hb,hc]) (by simp)).le

/-- This direction translates every three-loss obstruction into one
of three comparisons among the largest four labels. -/
theorem threeCapsRanked_of_shape {w : List Nat} {M a b c : Nat}
    (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c]) (h : ThreeCapShape w) :
    ThreeCapsRanked w M a b c := by
  obtain ⟨A,B,C,m,p,d,hW,hm,hp,hd,hEnd⟩ := h
  have hm' : m = M :=
    le_antisymm (hT.caps _ (by simp [hW])) (hm _ (hT.mem (by simp)))
  subst m
  rcases hEnd with ⟨rfl,hTail⟩ | ⟨z,hz,hMax⟩
  · rcases hTail with ⟨rfl,_⟩ | ⟨z,hz,hMax⟩
    · left
      have hW' : w = A++[M,p,d] := hW
      have Nd := List.nodup_cons.mp (List.nodup_append'.mp (hW' ▸ hN)).2.1
      refine ⟨A,p,d,hW',lt_of_le_of_ne (hp d (by simp)) ?_⟩
      intro e
      exact (List.nodup_cons.mp Nd.2).1 (by simp [e])
    · have hW' : w = A++M::(B++[p,d]) := by simpa using hW
      have H := threeCaps_rank_two_of_middle hN hW' hm hp hz hMax
      have he := H.unique hT.two_of_four rfl
      have ep : p = a := by simpa using he
      subst p
      have J := List.nodup_append'.mp (hW' ▸ hN)
      have JM := List.nodup_cons.mp J.2.1
      have JD := List.nodup_append'.mp JM.2
      have hR (x : Nat) : x ∈ A++B ↔ x ∈ w ∧ x ≠ M ∧ x ≠ a ∧ x ≠ d := by
        have hNMem (x : Nat) (hx : x ∈ A++B) :
            x ≠ M ∧ x ≠ a ∧ x ≠ d := by
          rcases List.mem_append.mp hx with hx | hx
          · exact ⟨fun e => J.2.2 hx (by simp [e]),fun e => J.2.2 hx (by simp [e]),
              fun e => J.2.2 hx (by simp [e])⟩
          · exact ⟨fun e => JM.1 (by simpa [e] using List.mem_append_left [a,d] hx),
              fun e => JD.2.2 hx (by simp [e]),fun e => JD.2.2 hx (by simp [e])⟩
        constructor
        · intro hx
          refine ⟨?_,hNMem _ hx⟩
          rw [hW']
          simpa [List.mem_append,or_assoc] using (show x ∈ A ∨ x=M ∨ x ∈ B ∨ x=a ∨ x=d from by
            rcases List.mem_append.mp hx with l | r
            · exact Or.inl l
            · exact Or.inr (Or.inr (Or.inl r)))
        · rintro ⟨hx,hM,hA,hD⟩
          rw [hW'] at hx
          simpa [List.mem_append,hM,hA,hD,or_assoc] using hx
      obtain ⟨hq,hQ⟩ := top_four_omit_last_max hT hR
      have heq : z = (if d=b then c else b) :=
        le_antisymm (hQ _ (List.mem_append_right _ hz)) (hMax _ hq)
      exact Or.inr (Or.inl ⟨A,B,d,hW',heq ▸ hz⟩)
  · have H := threeCaps_top_four_of_last hN hW hm hp hd hz hMax
    have he := H.unique hT rfl
    simp only [List.cons.injEq,and_true,true_and] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact Or.inr (Or.inr ⟨A,B,C,hW,hz⟩)

#print axioms threeCapsRanked_of_shape
#print axioms threeCaps_top_four_of_last
#print axioms threeCaps_rank_two_of_middle
end KiwiLean.Wave56_7

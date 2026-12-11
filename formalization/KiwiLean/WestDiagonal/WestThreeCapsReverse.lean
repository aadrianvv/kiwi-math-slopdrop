import KiwiLean.WestDiagonal.WestThreeCapsRanked

namespace KiwiLean.Wave56_7

theorem top_four_second_bound {w : List Nat} {M a b c x : Nat}
    (h : TopPrefix w [M,a,b,c]) (hx : x ∈ w) (hM : x ≠ M) : x ≤ a := by
  have ⟨cb,ba,aM⟩ := ranked_four_order h
  by_cases ha : x=a
  · omega
  by_cases hb : x=b
  · omega
  by_cases hc : x=c
  · omega
  exact (h.lt_of_not_mem hx (by simp [hM,ha,hb,hc]) (by simp)).le

theorem threeCaps_omit_mem {w A B C : List Nat} {m a b : Nat}
    (hN : w.Nodup) (hW : w = A++m::(B++a::(C++[b]))) :
    ∀ x, x ∈ A++B++C ↔ x ∈ w ∧ x ≠ m ∧ x ≠ a ∧ x ≠ b := by
  have P₁ : w.Perm (m::(A++B++a::(C++[b]))) := by
    rw [hW,List.append_assoc]
    exact List.perm_middle
  have P₂ : (m::(A++B++a::(C++[b]))).Perm (m::a::(A++B++C++[b])) := by
    refine List.Perm.cons _ ?_
    have H := @List.perm_middle Nat a (A++B) (C++[b])
    simpa [List.append_assoc] using H
  have P₃ : (m::a::(A++B++C++[b])).Perm ([m,a,b]++(A++B++C)) :=
    List.Perm.cons _ (List.Perm.cons _ (by simpa using (@List.perm_middle Nat b (A++B++C) [])))
  have PP := P₁.trans (P₂.trans P₃)
  have HD := (List.nodup_append'.mp (PP.nodup_iff.mp hN)).2.2
  intro x
  have hm := PP.mem_iff (a:=x)
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
  constructor
  · intro hx
    refine ⟨hm.mpr (Or.inr (by simpa only [List.mem_append] using hx)),?_,?_,?_⟩
    all_goals
      rintro rfl
      exact HD (by simp) hx
  · rintro ⟨hx,hm',ha',hb'⟩
    simpa only [List.mem_append,hm',ha',hb',false_or] using hm.mp hx

theorem threeCapsShape_of_ranked {w : List Nat} {M a b c : Nat}
    (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c]) (h : ThreeCapsRanked w M a b c) :
    ThreeCapShape w := by
  have HH := ranked_four_order hT
  rcases h with ⟨A,d,e,hW,hed⟩ | ⟨A,B,d,hW,hb⟩ | ⟨A,B,C,hW,hc⟩
  · have hL : 4 ≤ w.length := by
      obtain ⟨_,R,hP,_⟩ := hT
      have E := hP.length_eq
      simp only [List.length_append,List.length_cons,List.length_nil] at E
      omega
    refine ⟨A,[],[],M,d,e,hW,hT.caps,?_,by simp [Caps],Or.inl ⟨rfl,Or.inl ⟨rfl,?_⟩⟩⟩
    · intro x hx
      simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · intro he
      simp [hW,he] at hL
  · have hW' : w = A++M::(B++a::([]++[d])) := hW
    have H (x : Nat) : x ∈ A++B ↔ x ∈ w ∧ x ≠ M ∧ x ≠ a ∧ x ≠ d := by
      simpa using threeCaps_omit_mem hN hW' x
    have ND := List.nodup_cons.mp (List.nodup_append'.mp (hW ▸ hN)).2.1
    refine ⟨A,B,[],M,a,d,hW',hT.caps,?_,by simp [Caps],
      Or.inl ⟨rfl,Or.inr ⟨(if d=b then c else b),hb,(top_four_omit_last_max hT H).2⟩⟩⟩
    intro x hx
    exact top_four_second_bound hT (by rw [hW']; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      (by rintro rfl; exact ND.1 hx)
  · have O := threeCaps_omit_mem hN hW
    have N := List.nodup_cons.mp (List.nodup_append'.mp (hW ▸ hN)).2.1
    refine ⟨A,B,C,M,a,b,hW,hT.caps,?_,?_,Or.inr ⟨c,hc,?_⟩⟩
    · intro x hx
      exact top_four_second_bound hT (by rw [hW]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        (by rintro rfl; exact N.1 hx)
    · intro x hx
      have H := (O x).mp (List.mem_append_right _ hx)
      have ⟨hw,hM,ha,hb⟩ := H
      by_cases e : x=c
      · omega
      · exact le_trans (hT.lt_of_not_mem hw (by simp [hM,ha,hb,e]) (by simp)).le HH.1.le
    · have hcap := (top_four_omit_last_max hT (d:=b) O).2
      simpa using hcap

theorem threeCaps_ranked_iff {w : List Nat} {M a b c : Nat}
    (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c]) :
    ThreeCapShape w ↔ ThreeCapsRanked w M a b c :=
  ⟨threeCapsRanked_of_shape hN hT,threeCapsShape_of_ranked hN hT⟩

#print axioms threeCaps_ranked_iff
end KiwiLean.Wave56_7

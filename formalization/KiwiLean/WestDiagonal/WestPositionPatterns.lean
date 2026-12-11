import KiwiLean.WestDiagonal.WestPositions

namespace KiwiLean.Wave56_7

theorem suffix_pair_after_iff {w : List Nat} {M a d q : Nat}
    (hN : w.Nodup) (hqa : q≠a) (hqd : q≠d) :
    (∃ A B, w=A++M::(B++[a,d]) ∧ q∈B) ↔
      [a,d] <:+ w ∧ BeforeKey w M q := by
  constructor
  · rintro ⟨A,B,rfl,hq⟩
    exact ⟨List.suffix_append_of_suffix (List.suffix_cons_append),⟨A,B++[a,d],rfl,List.mem_append_left _ hq⟩⟩
  · rintro ⟨hs,⟨A,R,hW,hq⟩⟩
    have hr : R <:+ w := hW ▸ List.suffix_append_of_suffix (List.suffix_cons _ _)
    have hL : [a,d].length ≤ R.length := by
      by_contra! h
      have hh := List.suffix_of_suffix_length_le hr hs (Nat.le_of_lt h)
      have := hh.sublist.subset hq
      simp [hqa,hqd] at this
    obtain ⟨B,hB⟩ := List.suffix_iff_exists_eq_append.mp (List.suffix_of_suffix_length_le hs hr hL)
    refine ⟨A,B,hW.trans (congrArg (fun r => A++M::r) hB),?_⟩
    simpa [hB,hqa,hqd] using hq

theorem triple_before_last_iff {w : List Nat} {M a b c : Nat} (hN : w.Nodup)
    (hMb : M≠b) (hab : a≠b) (hcb : c≠b) :
    (∃ A B C, w=A++M::(B++a::(C++[b])) ∧ c∈C) ↔
      w.getLast?=some b ∧ BeforeKey w M a ∧ BeforeKey w a c := by
  constructor
  · rintro ⟨A,B,C,rfl,hc⟩
    refine ⟨List.getLast?_eq_some_iff.mpr ⟨A++M::(B++a::C),by simp [List.append_assoc]⟩,?_,?_⟩
    · exact ⟨A,B++a::(C++[b]),rfl,by simp⟩
    · refine ⟨A++M::B,C++[b],by simp [List.append_assoc],List.mem_append_left _ hc⟩
  · rintro ⟨hL,h₁,h₂⟩
    obtain ⟨z,rfl⟩ := List.getLast?_eq_some_iff.mp hL
    have h₁M : M∈z := by
      obtain ⟨U,V,hW,_⟩ := h₁
      have h : M ∈ U++M::V := by simp
      have hWm : M∈z++[b] := hW ▸ h
      simpa [hMb] using hWm
    have h₁a : a∈z := by
      obtain ⟨U,V,hW,h⟩ := h₁
      have hWm : a∈z++[b] := hW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)
      simpa [hab] using hWm
    have h₂c : c∈z := by
      obtain ⟨U,V,hW,h⟩ := h₂
      have hWm : c∈z++[b] := hW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)
      simpa [hcb] using hWm
    obtain ⟨A,B,C,hZ,hC⟩ := beforeKey_triple (List.nodup_append'.mp hN).1
      ((beforeKey_append_left hN h₁M h₁a).mp h₁) ((beforeKey_append_left hN h₁a h₂c).mp h₂)
    exact ⟨A,B,C,by simp [hZ,List.append_assoc],hC⟩

theorem double_position_iff {w : List Nat} {M a b c e : Nat}
    (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c,e]) :
    DoubleCapsRanked w M a b c e ↔
      ((w.getLast?=some a ∧ BeforeKey w b M) ∨ (w.getLast?=some b ∧ BeforeKey w a M)) ∧
        BeforeKey w M c ∧ BeforeKey w M e := by
  have ⟨he,hc,hb,ha⟩ := top_five_order hT
  constructor
  · rintro ⟨A,B,d,u,hW,hu,huA,hcB,heB⟩
    have hd : w.getLast?=some d :=
      List.getLast?_eq_some_iff.mpr ⟨A++M::B,by simp [hW,List.append_assoc]⟩
    obtain ⟨A₁,A₂,rfl⟩ := List.append_of_mem huA
    have beforeUM : BeforeKey w u M := by
      exact ⟨A₁,A₂++M::(B++[d]),by simp [hW,List.append_assoc],by simp⟩
    have C : BeforeKey w M c :=
      ⟨A₁++u::A₂,B++[d],hW,List.mem_append_left _ hcB⟩
    have E : BeforeKey w M e :=
      ⟨A₁++u::A₂,B++[d],hW,List.mem_append_left _ heB⟩
    refine ⟨?_,C,E⟩
    rcases hu with ⟨eu,ed⟩ | ⟨eu,ed⟩
    · exact Or.inr ⟨ed ▸ hd,eu ▸ beforeUM⟩
    · exact Or.inl ⟨ed ▸ hd,eu ▸ beforeUM⟩
  · rintro ⟨hEnd,hMC,hME⟩
    have build (d u : Nat) (hd : w.getLast?=some d) (hu : BeforeKey w u M)
        (hI : u=a ∧ d=b ∨ u=b ∧ d=a) : DoubleCapsRanked w M a b c e := by
      have HdM : d≠M := by rcases hI with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
      have Hdu : d≠u := by rcases hI with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
      have Hdc : d≠c := by rcases hI with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
      have Hde : d≠e := by rcases hI with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
      obtain ⟨Z,rfl⟩ := List.getLast?_eq_some_iff.mp hd
      have memZ (x : Nat) (hx : x∈Z++[d]) (hne : x≠d) : x∈Z := by simpa [hne] using hx
      have hM : M∈Z := memZ M (hT.mem (by simp)) (Ne.symm HdM)
      have hC : c∈Z := memZ c (hT.mem (by simp)) (Ne.symm Hdc)
      have hE : e∈Z := memZ e (hT.mem (by simp)) (Ne.symm Hde)
      have hU : u∈Z := memZ u (hT.mem (by rcases hI with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp)) (Ne.symm Hdu)
      have hn : Z.Nodup := (List.nodup_append'.mp hN).1
      obtain ⟨A,B,hZ⟩ := List.append_of_mem hM
      have hcb : c∈B :=
        (beforeKey_after_split hn hZ).mp ((beforeKey_append_left hN hM hC).mp hMC)
      have heb : e∈B :=
        (beforeKey_after_split hn hZ).mp ((beforeKey_append_left hN hM hE).mp hME)
      have hub : u∈A := by
        have hBM := (List.nodup_append'.mp (hZ ▸ hn)).2.2
        have h := (beforeKey_iff_idxOf_lt hn hU hM).mp ((beforeKey_append_left hN hU hM).mp hu)
        by_contra huA
        have hMN : M∉A := fun g => hBM g (by simp)
        rw [hZ,List.idxOf_append_of_notMem huA,List.idxOf_append_of_notMem hMN,List.idxOf_cons_self] at h
        omega
      exact ⟨A,B,d,u,by simp [hZ,List.append_assoc],hI,hub,hcb,heb⟩
    rcases hEnd with ⟨hd,hb⟩ | ⟨hd,ha⟩
    · exact build a b hd hb (Or.inr ⟨rfl,rfl⟩)
    · exact build b a hd ha (Or.inl ⟨rfl,rfl⟩)

#print axioms suffix_pair_after_iff
#print axioms triple_before_last_iff
#print axioms double_position_iff
end KiwiLean.Wave56_7

import KiwiLean.WestDiagonal.WestWitnessCorrect

namespace KiwiLean.Wave56_7

theorem profileWitness_total {n b : Nat} {o : List Nat} {gs : List (List Nat)}
    (hn : 8≤n) (hb : 1≤b) (hB : b≤3) (ho : o∈markerWords)
    (hG : gs.length=9) (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n) :
    ∃ B, profileWitness o (westActualProfile gs) b = .ok B := by
  obtain ⟨t,htt,-⟩ := westWitness_tail_query hn hb hB ho hG hOrd
  exact ⟨_,profileWitness_reduce htt
    (westWitness_last_query hn hb hB ho hG hOrd 1 (by decide) (by decide))
    (westWitness_last_query hn hb hB ho hG hOrd 2 (by decide) (by decide))
    (westWitness_last_query hn hb hB ho hG hOrd 3 (by decide) (by decide))⟩

theorem profileBad_correct {n : Nat} {o w : List Nat} {gs : List (List Nat)}
    (hn : 8≤n) (ho : o∈markerWords)
    (hG : gs.length=9) (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n)
    (hConcat : westAssemble (o.map (westMarkDecode n)) gs = w)
    (hw : w.Perm (List.range' 1 n))
    (hOrder : (w.filter fun a => a ∈ westActualMarkers n) = o.map (westMarkDecode n)) :
    profileBad o (westActualProfile gs) = .ok true ↔
      (westStackSort^[n-4]) w ≠ List.range' 1 n := by
  have C (b : Nat) (hb : 1≤b) (hB : b≤3) :=
    profileWitness_correct hn hb hB ho hG hOrd hConcat hw hOrder
  obtain ⟨v1,h1⟩ := profileWitness_total hn (b:=1) (by decide) (by decide) ho hG hOrd
  obtain ⟨v2,h2⟩ := profileWitness_total hn (b:=2) (by decide) (by decide) ho hG hOrd
  obtain ⟨v3,h3⟩ := profileWitness_total hn (b:=3) (by decide) (by decide) ho hG hOrd
  have H : profileBad o (westActualProfile gs) = .ok true ↔
      profileWitness o (westActualProfile gs) 1 = .ok true ∨
      profileWitness o (westActualProfile gs) 2 = .ok true ∨
      profileWitness o (westActualProfile gs) 3 = .ok true := by
    cases v1 <;> cases v2 <;> cases v3 <;> simp [profileBad,h1,h2,h3,bind,Except.bind,Pure.pure,Except.pure]
  rw [H,C 1 (by decide) (by decide),C 2 (by decide) (by decide),C 3 (by decide) (by decide),
    west_n_minus_four_failure_iff hw]
  constructor
  · intro h
    rcases h with h | h | h
    · exact ⟨1,hw.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega,by omega⟩),by decide,h⟩
    · exact ⟨2,hw.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega,by omega⟩),by decide,h⟩
    · exact ⟨3,hw.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega,by omega⟩),by decide,h⟩
  · rintro ⟨b,hb,hb3,hbP⟩
    have := (List.mem_range'_1.mp (hw.mem_iff.mp hb)).1
    interval_cases b
    · exact Or.inl hbP
    · exact Or.inr (Or.inl hbP)
    · exact Or.inr (Or.inr hbP)

#print axioms profileBad_correct
end KiwiLean.Wave56_7

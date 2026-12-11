import KiwiLean.WestDiagonal.WestActualWitnessSetup

namespace KiwiLean.Wave56_7

theorem westAssemble_filter (f : Nat → Bool) (ms : List Nat) (bs : List (List Nat))
    (hL : bs.length=ms.length+1) (hm : ∀ a∈ms, f a=true)
    (hB : ∀ l∈bs, ∀ b∈l, f b=false) :
    (westAssemble ms bs).filter f = ms := by
  induction ms generalizing bs with
  | nil =>
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp hL
    simp only [westAssemble,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact List.filter_eq_nil_iff.mpr (fun x hx H => by rw [hB l (by simp) x hx] at H; contradiction)
  | cons m ms ih =>
    cases bs with
    | nil => simp at hL
    | cons l bs =>
      have hN : l.filter f = [] := List.filter_eq_nil_iff.mpr
        (fun x hx H => by rw [hB l (by simp) x hx] at H; contradiction)
      rw [westAssemble,List.filter_append,hN,List.nil_append,List.filter_cons,
        hm m (by simp)]
      change m :: (westAssemble ms bs).filter f = m::ms
      rw [ih bs (by simpa using hL) (fun a ha => hm _ (by simp [ha]))
        (fun L hL a ha => hB _ (by simp [hL]) _ ha)]

theorem westWitness_left_top {n b : Nat} {o : List Nat} {gs : List (List Nat)}
    (hn : 8≤n) (hb : 1≤b) (hB : b≤3) (ho : o∈markerWords) (hG : gs.length=9)
    (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n) :
    westActualTopKeys n (westWitnessLeft n o gs b) =
      ([8,7,6,5,4].filter (fun a => (o.take (o.idxOf b)).contains a)).map (westMarkDecode n) := by
  have H := westMarkerWords_length ho
  have hi := List.idxOf_lt_length_of_mem (westMarkerWords_member ho hb (by omega))
  apply westActualTopKeys_encoded hn
  unfold westWitnessLeft
  apply westAssemble_filter
  · simp [List.length_take,min_eq_left hi.le,min_eq_left (show o.idxOf b+1≤gs.length by omega)]
  · intro a ha
    apply decide_eq_true
    have H := westMarkerWords_decoded hn ho
    exact H.mem_iff.mp (List.mem_map.mpr (by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact ⟨x,List.mem_of_mem_take hx,rfl⟩))
  · intro l hl a ha
    apply decide_eq_false
    intro hm
    exact westActualMarkers_disj hn hm (hOrd l (List.mem_of_mem_take hl) a ha)

#print axioms westWitness_left_top
end KiwiLean.Wave56_7

import KiwiLean.WestDiagonal.WestWitnessBoolSemantics
import KiwiLean.WestDiagonal.WestActualWitnessTop
import KiwiLean.WestDiagonal.WestActualOrder

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 1500000

def westWitnessTopCodes (o : List Nat) (b : Nat) : List Nat :=
  [8,7,6,5,4].filter (fun a => (o.take (o.idxOf b)).contains a)

theorem westWitnessTopCodes_mem {o : List Nat} {b a : Nat} (h : a ∈ westWitnessTopCodes o b) :
    4 ≤ a ∧ a ∈ o := by
  obtain ⟨hl,hr⟩ := List.mem_filter.mp h
  have E : a ∈ o.take (o.idxOf b) := by simpa using hr
  refine ⟨?_,List.mem_of_mem_take E⟩
  simp at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> decide

theorem westKeep_witness_eq {b : Nat} {l : List Nat} (hb : b∉l) :
    westKeep b l = westKeep (b+1) l := by
  unfold westKeep
  apply List.filter_congr
  intro a ha
  have H : a≠b := fun e => hb (e ▸ ha)
  have E : b≤a ↔ b+1≤a := by omega
  simp [E]

theorem profileWitness_correct {n b : Nat} {o w : List Nat} {gs : List (List Nat)}
    (hn : 8≤n) (hb : 1≤b) (hB : b≤3) (ho : o∈markerWords)
    (hG : gs.length=9) (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n)
    (hConcat : westAssemble (o.map (westMarkDecode n)) gs = w)
    (hw : w.Perm (List.range' 1 n))
    (hOrder : (w.filter fun a => a ∈ westActualMarkers n) = o.map (westMarkDecode n)) :
    profileWitness o (westActualProfile gs) b = .ok true ↔
      PreFlushSurvives (n-4) (highPrefix b w) := by
  let l := westWitnessLeft n o gs b
  let r := westWitnessRight n o gs b
  let u := westKeep (b+1) l
  let k := n-4
  let T := (westKeep (b+1) r).length
  let top := westWitnessTopCodes o b
  let V := (u.map (westMarkEncode n)).reverse
  let r1 := V[0]?.getD 0
  let r2 := V[1]?.getD 0
  let r3 := V[2]?.getD 0
  have Hsplit : w = l++b::r := hConcat.symm.trans (westWitness_actual_split hb hB ho hG)
  have hP : (l++b::r).Perm (List.range' 1 n) := Hsplit ▸ hw
  have hN := hw.nodup_iff.mpr List.nodup_range'
  have hNl := List.nodup_append'.mp (Hsplit ▸ hN)
  have hNot : b∉l := fun h => hNl.2.2 h (by simp)
  have hHigh : highPrefix b w = u := by rw [Hsplit,highPrefix_split l r hNot,westKeep_witness_eq hNot]
  have hNu : u.Nodup := westKeep_nodup _ _ hNl.1
  have hSum := highPrefix_partition_lengths hb l r hP
  rw [← Hsplit,hHigh] at hSum
  change u.length + T = n-b at hSum
  have hShort : u.length ≤ k+3 := by dsimp [k]; omega
  have hSpan := preFlushSurvives_shape_iff (by dsimp [k]; omega : 3≤k) hNu hShort
  rw [hHigh,hSpan]
  obtain ⟨t,htt,htr⟩ := westWitness_tail_query hn hb hB ho hG hOrd
  change (if T≤3-b then t=T else 3-b<t) at htr
  have H1 : profileLast o (westActualProfile gs) b 1 (List.range (o.idxOf b+1)).reverse = .ok r1 :=
    westWitness_last_query hn hb hB ho hG hOrd 1 (by decide) (by decide)
  have H2 : profileLast o (westActualProfile gs) b 2 (List.range (o.idxOf b+1)).reverse = .ok r2 :=
    westWitness_last_query hn hb hB ho hG hOrd 2 (by decide) (by decide)
  have H3 : profileLast o (westActualProfile gs) b 3 (List.range (o.idxOf b+1)).reverse = .ok r3 :=
    westWitness_last_query hn hb hB ho hG hOrd 3 (by decide) (by decide)
  rw [profileWitness_reduce htt H1 H2 H3]
  by_cases Ht : T≤3-b
  · have E : t=T := by simpa only [ite_eq_left Ht] using htr
    subst t
    rw [ite_eq_right (not_lt_of_ge Ht),Except.ok.injEq]
    obtain ⟨hh,hTop⟩ := westActual_prefix_excess hn hb hB hP Ht
    have Htop : westActualTopKeys n l = top.map (westMarkDecode n) :=
      westWitness_left_top hn hb hB ho hG hOrd
    have HA := westActualTopKeys_topPrefix hn hB hP
    rw [Htop] at HA hTop
    refine westWitnessBool_semantics (by dsimp [k]; omega) (by omega) hNu hh HA
      (by simpa only [List.length_map,top,T,westWitnessTopCodes] using hTop) ?_ ?_
    · intro a ha
      have hh := (westWitnessTopCodes_mem ha).1
      refine ⟨?_,?_,?_⟩
      · simpa only [H1,Except.ok.injEq] using westWitness_last_key hn hb hB ho hG hOrd 1 (by decide) (by decide) hh
      · simpa only [H2,Except.ok.injEq] using westWitness_last_key hn hb hB ho hG hOrd 2 (by decide) (by decide) hh
      · simpa only [H3,Except.ok.injEq] using westWitness_last_key hn hb hB ho hG hOrd 3 (by decide) (by decide) hh
    · intro a ha c hc
      have Ha : westMarkDecode n a∈westActualTopKeys n l := by
        rw [Htop]; exact List.mem_map_of_mem (f:=westMarkDecode n) ha
      have Hc : westMarkDecode n c∈westActualTopKeys n l := by
        rw [Htop]; exact List.mem_map_of_mem (f:=westMarkDecode n) hc
      have E := westActualTopKey_tau hn hB hP Ha Hc
      rw [← Hsplit] at E
      exact ((westMarker_before_iff hn hN hOrder (westWitnessTopCodes_mem ha).2
        (westWitnessTopCodes_mem hc).2).symm.trans E.symm)
  · have hh : 3-b<t := by simpa only [ite_eq_right Ht] using htr
    have hx : u.length≤k := by dsimp [k]; omega
    rw [ite_eq_left hh]
    simp [CutoffShape,show ¬ k<u.length by omega,show ¬ k+2≤u.length by omega,show u.length≠k+3 by omega]

#print axioms profileWitness_correct
end KiwiLean.Wave56_7

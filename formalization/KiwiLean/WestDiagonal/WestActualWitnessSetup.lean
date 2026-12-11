import KiwiLean.WestDiagonal.WestActualDecomposition
import KiwiLean.WestDiagonal.WestActualTail
import KiwiLean.WestDiagonal.WestActualRead

namespace KiwiLean.Wave56_7

def westActualProfile (gs : List (List Nat)) : Array (Option Nat) :=
  Array.ofFn (fun j : Fin 9 => some (min (gs[j.val]?.getD []).length 3))

theorem westActualProfile_lookup (gs : List (List Nat)) {j : Nat} (h : j<9) :
    (westActualProfile gs)[j]?.join = some (min (gs[j]?.getD []).length 3) := by
  simp [westActualProfile,h]

def westWitnessLeft (n : Nat) (o : List Nat) (gs : List (List Nat)) (b : Nat) : List Nat :=
  westAssemble ((o.take (o.idxOf b)).map (westMarkDecode n)) (gs.take (o.idxOf b+1))

def westWitnessRight (n : Nat) (o : List Nat) (gs : List (List Nat)) (b : Nat) : List Nat :=
  westAssemble ((o.drop (o.idxOf b+1)).map (westMarkDecode n)) (gs.drop (o.idxOf b+1))

theorem westMarkerWords_length {o : List Nat} (ho : o∈markerWords) : o.length=8 := by
  exact (List.mem_permutations'.mp ho).length_eq.trans (by simp)

theorem westMarkerWords_member {o : List Nat} (ho : o∈markerWords) {b : Nat}
    (hb : 1≤b) (hB : b≤8) : b∈o := by
  exact (List.mem_permutations'.mp ho).mem_iff.mpr (List.mem_range'_1.mpr ⟨hb,by omega⟩)

theorem westWitness_actual_split {n b : Nat} {o : List Nat} {gs : List (List Nat)}
    (hb : 1≤b) (hB : b≤3) (ho : o∈markerWords) (hG : gs.length=9) :
    westAssemble (o.map (westMarkDecode n)) gs =
      westWitnessLeft n o gs b ++ b :: westWitnessRight n o gs b := by
  have H := westMarkerWords_length ho
  have hi := List.idxOf_lt_length_of_mem (westMarkerWords_member ho hb (by omega))
  have HH := westAssemble_at n o gs (o.idxOf b) hi (by omega)
  rw [List.getElem_idxOf] at HH
  simpa [westWitnessLeft,westWitnessRight,westMarkDecode,hB] using HH

theorem westWitness_tail_query {n b : Nat} {o : List Nat} {gs : List (List Nat)}
    (hn : 8≤n) (hb : 1≤b) (hB : b≤3) (ho : o∈markerWords) (hG : gs.length=9)
    (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n) :
    let i := o.idxOf b
    let T := (westKeep (b+1) (westWitnessRight n o gs b)).length
    ∃ t, profileTail (westActualProfile gs) (3-b) ((o.drop (i+1)).countP (b < ·))
      (List.range' (i+1) (8-i)) = .ok t ∧
      (if T ≤ 3-b then t=T else 3-b<t) := by
  dsimp
  have H := westMarkerWords_length ho
  have hi := List.idxOf_lt_length_of_mem (westMarkerWords_member ho hb (by omega))
  have hh (j : Nat) (h : j∈List.range' (o.idxOf b+1) (8-o.idxOf b)) :
      (westActualProfile gs)[j]?.join=some (min (gs[j]?.getD []).length 3) := by
    apply westActualProfile_lookup
    have := (List.mem_range'_1.mp h).2
    omega
  have K := profileTail_full (westActualProfile gs) (fun j => (gs[j]?.getD []).length)
      (3-b) ((o.drop (o.idxOf b+1)).countP (b < ·)) (by omega)
      (List.range' (o.idxOf b+1) (8-o.idxOf b)) hh
  rw [westWitnessRight,westActualTail_count n hn o gs (o.idxOf b) b (by omega) hB H hG hOrd]
  exact K

theorem westWitness_last_query {n b : Nat} {o : List Nat} {gs : List (List Nat)}
    (hn : 8≤n) (hb : 1≤b) (hB : b≤3) (ho : o∈markerWords) (hG : gs.length=9)
    (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n) (k : Nat) (hk : 1≤k) (hK : k≤3) :
    profileLast o (westActualProfile gs) b k (List.range (o.idxOf b+1)).reverse =
      .ok (((westKeep (b+1) (westWitnessLeft n o gs b)).map (westMarkEncode n)).reverse[k-1]?.getD 0) := by
  have H := westMarkerWords_length ho
  have hi := List.idxOf_lt_length_of_mem (westMarkerWords_member ho hb (by omega))
  have hh (j : Nat) (h : j∈(List.range (o.idxOf b+1)).reverse) :
      (westActualProfile gs)[j]?.join=some (min (gs[j]?.getD []).length 3) := by
    apply westActualProfile_lookup
    have := List.mem_range.mp (List.mem_reverse.mp h)
    omega
  rw [profileLast_full _ _ _ _ (fun j => (gs[j]?.getD []).length) _ hk hK hh,
      profileBackwardWord_actual n hn o gs b (o.idxOf b) hB hi.le (by omega) hOrd]
  rfl

#print axioms westWitness_tail_query
#print axioms westWitness_last_query
end KiwiLean.Wave56_7

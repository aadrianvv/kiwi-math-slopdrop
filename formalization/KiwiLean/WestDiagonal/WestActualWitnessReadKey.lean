import KiwiLean.WestDiagonal.WestActualWitnessSetup

namespace KiwiLean.Wave56_7

theorem westMarkEncode_eq_top_iff {n x i : Nat} (hn : 8≤n) (hi : 4 ≤ i) :
    westMarkEncode n x = i ↔ x=westMarkDecode n i := by
  unfold westMarkEncode westMarkDecode
  have hI : ¬i≤3 := by omega
  rw [ite_eq_right hI]
  by_cases H : x≤3
  · rw [ite_eq_left H]
    omega
  · rw [ite_eq_right H]
    by_cases H' : n-4≤x
    · rw [ite_eq_left H']
      omega
    · rw [ite_eq_right H']
      omega

theorem westWitness_last_key {n b : Nat} {o : List Nat} {gs : List (List Nat)}
    (hn : 8≤n) (hb : 1≤b) (hB : b≤3) (ho : o∈markerWords) (hG : gs.length=9)
    (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n) (k : Nat) (hk : 1≤k) (hK : k≤3)
    {a : Nat} (ha : 4 ≤ a) :
    profileLast o (westActualProfile gs) b k (List.range (o.idxOf b+1)).reverse = .ok a ↔
      (westKeep (b+1) (westWitnessLeft n o gs b)).reverse[k-1]? = some (westMarkDecode n a) := by
  rw [westWitness_last_query hn hb hB ho hG hOrd k hk hK,← List.map_reverse,List.getElem?_map]
  cases E : (westKeep (b+1) (westWitnessLeft n o gs b)).reverse[k-1]? with
  | none => simp; omega
  | some x => simp [westMarkEncode_eq_top_iff hn ha]

#print axioms westWitness_last_key
end KiwiLean.Wave56_7

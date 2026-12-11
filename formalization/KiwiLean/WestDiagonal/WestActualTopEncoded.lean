import KiwiLean.WestDiagonal.WestActualTopKeys

namespace KiwiLean.Wave56_7

theorem westDecode_top_mem {n i : Nat} (hn : 8≤n) (hi : 4 ≤ i ∧ i ≤ 8) :
    westMarkDecode n i∈westActualMarkers n := by
  rw [westActualMarkers_mem]
  unfold westMarkDecode
  rw [ite_eq_right (by omega)]
  omega

theorem westDecode_top_range (n : Nat) (hn : 8≤n) :
    [8,7,6,5,4].map (westMarkDecode n) = (List.range' (n-4) 5).reverse := by
  simp [westMarkDecode,List.range'_succ]
  omega

theorem westActualTopKeys_encoded {n : Nat} (hn : 8≤n) {l o : List Nat}
    (hO : (l.filter fun a => a ∈ westActualMarkers n) = o.map (westMarkDecode n)) :
    westActualTopKeys n l =
      ([8,7,6,5,4].filter (fun a => o.contains a)).map (westMarkDecode n) := by
  unfold westActualTopKeys
  rw [← westDecode_top_range n hn,List.filter_map]
  apply congrArg (List.map (westMarkDecode n))
  apply List.filter_congr
  intro i hi
  have H : 4 ≤ i ∧ i ≤ 8 := by simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hM := westDecode_top_mem hn H
  simp only [Function.comp_apply,List.contains_eq_mem]
  congr 1
  apply propext
  constructor
  · intro hm
    have H : westMarkDecode n i ∈ (l.filter fun a => a ∈ westActualMarkers n) :=
      List.mem_filter.mpr ⟨hm,decide_eq_true hM⟩
    rw [hO] at H
    rcases List.mem_map.mp H with ⟨j,hj,hji⟩
    obtain rfl := (westMarkDecode_strictMono hn).injective hji
    exact hj
  · intro hm
    have H := List.mem_map_of_mem (f := westMarkDecode n) hm
    rw [← hO] at H
    exact (List.mem_filter.mp H).1

#print axioms westActualTopKeys_encoded
end KiwiLean.Wave56_7

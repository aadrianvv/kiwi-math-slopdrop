import KiwiLean.WestDiagonal.WestActualTopKeys
import KiwiLean.WestDiagonal.WestPositions

namespace KiwiLean.Wave56_7

theorem westIdx_map {f : Nat → Nat} (hf : Function.Injective f) (w : List Nat) (a : Nat) :
    (w.map f).idxOf (f a) = w.idxOf a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons]
    by_cases h : x=a
    · subst x
      simp
    · rw [List.idxOf_cons_ne _ h,List.idxOf_cons_ne _ (fun h' => h (hf h')),ih]

theorem westMarker_before_iff {n : Nat} (hn : 8≤n) {w o : List Nat}
    (hN : w.Nodup)
    (hO : (w.filter fun a => a∈westActualMarkers n) = o.map (westMarkDecode n))
    {a b : Nat} (ha : a∈o) (hb : b∈o) :
    BeforeKey w (westMarkDecode n a) (westMarkDecode n b) ↔ o.idxOf a < o.idxOf b := by
  have hA := List.mem_map_of_mem (f := westMarkDecode n) ha
  have hB := List.mem_map_of_mem (f := westMarkDecode n) hb
  have HA := List.mem_filter.mp (hO.symm ▸ hA)
  have HB := List.mem_filter.mp (hO.symm ▸ hB)
  rw [← beforeKey_filter hN (fun a => decide (a ∈ westActualMarkers n)) HA.2 HB.2,hO]
  have hN' : (o.map (westMarkDecode n)).Nodup := hO ▸ hN.filter _
  rw [beforeKey_iff_idxOf_lt hN' hA hB,
    westIdx_map (westMarkDecode_strictMono hn).injective,
    westIdx_map (westMarkDecode_strictMono hn).injective]

/-- View the alphabet of a witness prefix by retaining only top markers.
Unmarked labels remain in the full prefix, but cannot change a
comparison between two of these visible keys. -/
theorem westActualTopKey_tau {n b : Nat} (hn : 8≤n) (hb : b≤3) {l r : List Nat}
    (hP : (l++b::r).Perm (List.range' 1 n)) {a c : Nat}
    (ha : a∈westActualTopKeys n l) (hc : c∈westActualTopKeys n l) :
    BeforeKey (westKeep (b+1) l) a c ↔ BeforeKey (l++b::r) a c := by
  have hN := hP.nodup_iff.mpr List.nodup_range'
  have ha' := westActualTopKeys_mem.mp ha
  have hc' := westActualTopKeys_mem.mp hc
  unfold westKeep
  rw [beforeKey_filter (List.nodup_append'.mp hN).1 _
      (decide_eq_true (by omega)) (decide_eq_true (by omega)),
    beforeKey_append_left hN ha'.2 hc'.2]

#print axioms westMarker_before_iff
end KiwiLean.Wave56_7

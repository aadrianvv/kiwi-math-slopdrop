import KiwiLean.WestDiagonal.WestActualMarkers
import KiwiLean.WestDiagonal.WestCutoffRanks

namespace KiwiLean.Wave56_7

def westActualTopKeys (n : Nat) (l : List Nat) : List Nat :=
  ((List.range' (n-4) 5).reverse).filter (fun a => a ∈ l)

theorem westActualTopKeys_mem {n x : Nat} {l : List Nat} :
    x∈westActualTopKeys n l ↔ (n-4≤x ∧ x<n-4+5) ∧ x∈l := by
  simp [westActualTopKeys,List.mem_range'_1]

theorem westActualTopKeys_topPrefix {n b : Nat} {l r : List Nat}
    (hn : 8≤n) (hb : b≤3) (hw : (l++b::r).Perm (List.range' 1 n)) :
    TopPrefix (westKeep (b+1) l) (westActualTopKeys n l) := by
  have H := hw.nodup_iff.mpr List.nodup_range'
  have hL := (List.nodup_append'.mp H).1
  apply TopPrefix.of_dominant (westKeep_nodup _ _ hL)
  · apply List.Pairwise.filter
    exact (List.pairwise_lt_range' (s:=n-4) (n:=5)).reverse
  · intro x hx
    obtain ⟨hl,hm⟩ := westActualTopKeys_mem.mp hx
    exact westKeep_mem.mpr ⟨hm,by omega⟩
  · intro x hx hNo t ht
    obtain ⟨hxL,hxB⟩ := westKeep_mem.mp hx
    obtain ⟨ht,_⟩ := westActualTopKeys_mem.mp ht
    have H := List.mem_range'_1.mp (hw.mem_iff.mp (List.mem_append_left _ hxL))
    by_contra! h
    exact hNo (westActualTopKeys_mem.mpr ⟨⟨by omega,by omega⟩,hxL⟩)

theorem westActualTopKeys_enough {n b : Nat} {l r : List Nat}
    (hn : 8≤n) (hb : b≤3) (hw : (l++b::r).Perm (List.range' 1 n)) :
    5 ≤ (westActualTopKeys n l).length + (westKeep (b+1) r).length := by
  let T := (List.range' (n-4) 5).reverse
  let Q := T.filter (fun a => !(decide (a ∈ l)))
  have P := (List.filter_append_perm (fun a => decide (a ∈ l)) T).length_eq
  have Hlen : (westActualTopKeys n l).length + Q.length = 5 := by
    simpa [westActualTopKeys,T,Q] using P
  have hN : Q.Nodup := (List.nodup_reverse.mpr List.nodup_range').filter _
  have hsub : Q ⊆ westKeep (b+1) r := by
    intro x hx
    obtain ⟨hxT,hxL⟩ := List.mem_filter.mp hx
    have H := List.mem_range'_1.mp (List.mem_reverse.mp hxT)
    have hX : x∈l++b::r := hw.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    have hNot : x∉l := by simpa using hxL
    have hXm : x≠b := by omega
    exact westKeep_mem.mpr ⟨(List.mem_cons.mp ((List.mem_append.mp hX).resolve_left hNot)).resolve_left hXm,
      by omega⟩
  have Hn := List.Nodup.length_le_of_subset hN hsub
  omega

theorem westActual_prefix_excess {n b : Nat} {l r : List Nat}
    (hn : 8≤n) (hb : 1≤b) (hb3 : b≤3) (hw : (l++b::r).Perm (List.range' 1 n))
    (hT : (westKeep (b+1) r).length ≤ 3-b) :
    let D := 3-b-(westKeep (b+1) r).length
    (westKeep (b+1) l).length = n-4+1+D ∧ 1+2*D ≤ (westActualTopKeys n l).length := by
  have H := highPrefix_partition_lengths hb l r hw
  have Hn := hw.nodup_iff.mpr List.nodup_range'
  have hbl : b ∉ l := fun h => (List.nodup_append'.mp Hn).2.2 h (by simp)
  have he : westKeep b l = westKeep (b+1) l := by
    unfold westKeep
    apply List.filter_congr
    intro a ha
    have H : a≠b := fun e => hbl (e ▸ ha)
    have E : b≤a ↔ b+1≤a := by omega
    simp [E]
  rw [highPrefix_split l r hbl,he] at H
  have K := westActualTopKeys_enough hn hb3 hw
  dsimp
  omega

#print axioms westActual_prefix_excess
end KiwiLean.Wave56_7

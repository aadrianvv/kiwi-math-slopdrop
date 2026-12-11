import KiwiLean.WestDiagonal.WestGappedComplete
import KiwiLean.WestDiagonal.WestBefore
import KiwiLean.WestDiagonal.WestProfileClassifier

namespace KiwiLean.Wave56_7

def westMarkDecode (n i : Nat) : Nat := if i≤3 then i else n+(i-4)-4

def westActualMarkers (n : Nat) : List Nat :=
  [1,2,3] ++ List.range' (n-4) 5

def westOrdinaryAlphabet (n : Nat) : Finset Nat :=
  (List.range' 4 (n-8)).toFinset

theorem westActualMarkers_mem {n x : Nat} :
    x∈westActualMarkers n ↔ (1≤x ∧ x≤3) ∨ (n-4≤x ∧ x<n-4+5) := by
  simp [westActualMarkers,List.mem_range'_1]
  omega

theorem westOrdinaryAlphabet_mem {n x : Nat} :
    x∈westOrdinaryAlphabet n ↔ 4≤x ∧ x<4+(n-8) := by
  simp [westOrdinaryAlphabet,List.mem_range'_1]

theorem westActualMarkers_nodup (n : Nat) (hn : 8≤n) :
    (westActualMarkers n).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨by decide,List.nodup_range',?_⟩
  intro x hl hr
  simp [List.mem_range'_1] at hl hr
  omega

theorem westActualMarkers_disj {n x : Nat} (hn : 8≤n) (hx : x∈westActualMarkers n) :
    x ∉ westOrdinaryAlphabet n := by
  rw [westActualMarkers_mem] at hx
  rw [westOrdinaryAlphabet_mem]
  omega

theorem westActualMarkers_cover (n : Nat) (hn : 8≤n) :
    westOrdinaryAlphabet n ∪ (westActualMarkers n).toFinset = (List.range' 1 n).toFinset := by
  ext x
  simp only [Finset.mem_union,westOrdinaryAlphabet_mem,List.mem_toFinset,westActualMarkers_mem,List.mem_range'_1]
  omega

theorem westActualMarkers_apart {n x a : Nat} (hn : 8≤n) (hx : x∈westActualMarkers n)
    (ha : a∈westOrdinaryAlphabet n) : (3<x → a<x) ∧ (x≤3 → x<a) := by
  rw [westActualMarkers_mem] at hx
  rw [westOrdinaryAlphabet_mem] at ha
  omega

theorem westMarkDecode_le3 {n i : Nat} (hn : 8≤n) :
    westMarkDecode n i≤3 ↔ i≤3 := by
  unfold westMarkDecode
  split <;> omega

theorem westMarkDecode_strictMono {n : Nat} (hn : 8≤n) :
    StrictMono (westMarkDecode n) := by
  intro a b hab
  unfold westMarkDecode
  split <;> split <;> omega

theorem westMarkDecode_range (n : Nat) (hn : 8≤n) :
    (List.range' 1 8).map (westMarkDecode n) = westActualMarkers n := by
  rw [westActualMarkers]
  have E : List.range' 1 8 = [1,2,3,4,5,6,7,8] := by decide
  rw [E]
  simp [westMarkDecode,List.range'_succ]
  omega


theorem westMarkerWords_decoded {n : Nat} (hn : 8≤n) {o : List Nat} (ho : o∈markerWords) :
    (o.map (westMarkDecode n)).Perm (westActualMarkers n) := by
  unfold markerWords at ho
  exact ((List.mem_permutations'.mp ho).map (westMarkDecode n)).trans
    (List.Perm.of_eq (westMarkDecode_range n hn))

theorem westActualWords_marker_order {n : Nat} (hn : 8≤n) {w : List Nat}
    (hw : w∈westWordsFinset ((List.range' 1 n).toFinset)) :
    ∃! o : List Nat, o ∈ markerWords ∧
      (w.filter fun a => a∈westActualMarkers n) = o.map (westMarkDecode n) := by
  have E := (mem_westWordsFinset.mp hw).2
  let V := w.filter (fun a => a∈westActualMarkers n)
  have Hv : V.Perm (westActualMarkers n) := by
    refine (List.perm_ext_iff_of_nodup ((mem_westWordsFinset.mp hw).1.filter _) (westActualMarkers_nodup n hn)).mpr ?_
    intro a
    simp only [List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rw [← List.mem_toFinset,E,List.mem_toFinset]
    have H := westActualMarkers_mem.mp h
    apply List.mem_range'_1.mpr
    omega
  rw [← westMarkDecode_range n hn] at Hv
  have H := List.mem_permutations'.mpr Hv
  rw [← List.map_permutations',List.mem_map] at H
  obtain ⟨o,ho,hV⟩ := H
  refine ⟨o,⟨ho,hV.symm⟩,?_⟩
  intro p hp
  exact List.map_injective_iff.mpr (westMarkDecode_strictMono hn).injective (hp.2.symm.trans hV.symm)

#print axioms westActualWords_marker_order
end KiwiLean.Wave56_7

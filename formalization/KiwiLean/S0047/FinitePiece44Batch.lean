import KiwiLean.S0047.FinitePiece44Library
import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteUniversalPeel

/-! Suffixes for targets of height seven through ten at degree 44,
grouped by the first two rows and the gaps at rows two and three. -/
namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000

def targets (x y : ℕ) :=
  (List.range 4).flatMap fun i => (List.range 2).flatMap fun j =>
    let z := y-i
    let u := z-j
    ((quickPartitionRows (44-(x+y+z+u)) u).filter
      (fun l => decide (3 ≤ l.length ∧ l.length ≤ 6))).map (fun l => x::y::z::u::l)

def scanPlans : List (List ℕ) → List Recipe → Bool
  | [],_ => true
  | _::_,[] => false
  | v::vs,p::ps => p.verify library (finiteSourceRows 34) v && scanPlans vs ps

def batch (x y : ℕ) := scanPlans (targets x y)

def Covered := ∀ x y : ℕ, 5 ≤ x → x ≤ 12 → y ≤ x → x ≤ y+1 →
    ∃ ps, batch x y ps = true

theorem scan_sound {ls : List (List ℕ)} {ps : List Recipe}
    (ok : scanPlans ls ps = true) {l : List ℕ} (mem : l ∈ ls) :
    ∃ p : Recipe, p.verify library (finiteSourceRows 34) l = true := by
  induction ls generalizing ps with
  | nil => simp at mem
  | cons a ls ih =>
    cases ps with
    | nil => contradiction
    | cons h hs =>
      rw [scanPlans,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨h,ok.1⟩
      exact ih ok.2 mem

private theorem length_le {l : List ℕ} (pos : ∀ i ∈ l, 0 < i) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at pos
    simp only [List.length_cons,List.sum_cons]
    have := ih pos.2
    omega

attribute [local irreducible] finiteSource signedMultiplicity library in
theorem small (good : ∀ a ∈ library, Tile.Valid a) (cover : Covered)
    {μ : YoungDiagram} (area : μ.card = 44) (height : 7 ≤ μ.colLen 0)
    (low : μ.colLen 0 ≤ 10) (wide : 5 ≤ μ.rowLen 0)
    (thin : μ.rowLen 0 ≤ μ.rowLen 1+1) (mid : μ.rowLen 1 ≤ μ.rowLen 2+3)
    (lo : μ.rowLen 2 ≤ μ.rowLen 3+1) :
    Both (finiteSource 34) μ := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (4+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::μ.rowLen 2::μ.rowLen 3::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have H := rowLens_in_partitionRows μ
  rw [area,rows,mem_partitionRows] at H
  obtain ⟨size,sort,pos⟩ := H
  have len : l.length = k := by simp [l]
  simp only [List.sum_cons] at size
  simp only [List.sortedGE_iff_pairwise,List.pairwise_cons] at sort
  have mass := length_le (l:=l) (fun j hj => (pos j (by simp [hj])).1)
  have yz := μ.rowLen_anti 1 2 (by decide)
  have zu := μ.rowLen_anti 2 3 (by decide)
  obtain ⟨ps,pass⟩ := cover _ _ wide (by omega) (μ.rowLen_anti 0 1 (by decide)) thin
  have mem : μ.rowLens ∈ targets (μ.rowLen 0) (μ.rowLen 1) := by
    refine List.mem_flatMap.mpr ⟨μ.rowLen 1-μ.rowLen 2,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨μ.rowLen 2-μ.rowLen 3,List.mem_range.mpr (by omega),?_⟩
    dsimp only
    rw [Nat.sub_sub_self yz,Nat.sub_sub_self zu]
    refine List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨?_,decide_eq_true (by omega)⟩,rows.symm⟩
    rw [quickPartitionRows_eq,mem_partitionRows]
    exact ⟨by omega,List.sortedGE_iff_pairwise.mpr sort.2.2.2.2,fun j hj=>
      ⟨(pos j (by simp [hj])).1,sort.2.2.2.1 j hj⟩⟩
  obtain ⟨p,hp⟩ := scan_sound pass mem
  rw [←source_as_rows]
  exact Recipe.sound good hp

#print axioms small
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour

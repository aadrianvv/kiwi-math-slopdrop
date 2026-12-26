import KiwiLean.S0047.FiniteEightSmall
import KiwiLean.S0047.FiniteEightRoom
import KiwiLean.S0047.FiniteEightEdge

/-! Selection of the guarded cuts for seven through nine rows. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR Finset
set_option maxHeartbeats 350000

theorem short_choice {μ : YoungDiagram} (area : μ.card = 42)
    (height : 7 ≤ μ.colLen 0) (short : μ.colLen 0 ≤ 9)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+3)
    (side : 3 ≤ μ.colLen 1) (flat : μ.rowLen 2 ≤ μ.rowLen 3+1) :
    SixCarve μ 3 ∨ TwinCarve μ 3 := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ μ.rowLen 0)
  let l := (List.range k).map (fun i => μ.colLen (4+i))
  have cols : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::μ.colLen 2::μ.colLen 3::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    rfl
  have H := μ.colLen_anti 0 1 (by decide)
  have I := μ.colLen_anti 1 2 (by decide)
  have J := μ.colLen_anti 2 3 (by decide)
  have bound : ∀ i ∈ l, i ≤ μ.colLen 3 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.colLen_anti _ _ (by omega)
  have orig : μ = columnShape (μ.colLen 0::μ.colLen 1::μ.colLen 2::μ.colLen 3::l) := by
    rw [←cols,Shape.original_columns]
  have S := μ.transpose.sum_rowLens_eq_card
  rw [card_transpose,area,cols] at S
  simp only [List.sum_cons] at S

  obtain ⟨D,W,Q⟩ := nine_room area short wide thin
  have K (d : ℕ) : rowPrefix μ d = min d (μ.colLen 0)+(min d (μ.colLen 1)+(min d (μ.colLen 2)+
      (min d (μ.colLen 3)+space d l))) :=
    (congrArg (fun ν => rowPrefix ν d) orig).trans (rowsum_columns _ _)
  rw [orig]
  by_cases top : μ.colLen 0 = 9
  · rw [top]
    left
    refine short_nine side (by omega) (by omega) I ?_ (by rw [List.sum_cons];omega) ?_
    · simp only [List.forall_mem_cons]
      exact ⟨J,fun i hi=>(bound i hi).trans J⟩
    rw [K] at W Q
    rw [show space 3 (μ.colLen 3::l) = min 3 (μ.colLen 3)+space 3 l by rfl]
    rw [min_eq_left side,min_eq_left (show 3 ≤ μ.colLen 0 by omega)] at W Q
    omega
  have a8 : μ.colLen 0 ≤ 8 := by omega
  by_cases edge : μ.colLen 2 = 2
  · rw [edge]
    refine short_edge height a8 side H ?_ (by rw [List.sum_cons];omega)
    simp only [List.forall_mem_cons]
    exact ⟨by omega,fun i hi=>(bound i hi).trans (by omega)⟩
  right
  have C : 3 ≤ μ.colLen 2 := by omega
  have B : 4 ≤ μ.colLen 1 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
    (by have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (show 2 < μ.colLen 2 from C))
        omega : 1 < μ.rowLen 3))
  obtain ⟨H3,H2,F⟩ := eight_room area a8
  have lim : ∀ i ∈ l, i ≤ 8 := fun i hi => (bound i hi).trans (by omega)
  by_cases two : 15 ≤ rowPrefix μ 2
  · refine short_twins (d:=2) (Or.inl rfl) height a8 B (by omega) C (by omega)
      D (by omega) (by omega) lim ?_
    rw [K] at two H2 F
    rw [min_eq_left (show 2 ≤ μ.colLen 0 by omega),min_eq_left (show 2 ≤ μ.colLen 1 by omega),
      min_eq_left (show 2 ≤ μ.colLen 2 by omega),min_eq_left D] at two H2 F
    omega
  obtain ⟨C5,D4⟩ := F.resolve_left (by omega)
  refine short_twins (d:=3) (Or.inr ⟨rfl,C5,D4⟩) height a8 (by omega) (by omega)
    C (by omega) D (by omega) (by omega) lim ?_
  rw [K] at H3
  rw [min_eq_left (show 3 ≤ μ.colLen 0 by omega),min_eq_left side,min_eq_left C,
    min_eq_left (show 3 ≤ μ.colLen 3 by omega)] at H3
  omega

#print axioms short_choice
end
end KiwiLean.S0047.FiniteCore.Eight

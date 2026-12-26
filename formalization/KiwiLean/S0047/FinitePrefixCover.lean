import KiwiLean.S0047.FinitePrefixTree
import KiwiLean.S0047.FiniteTwistResidual

/-! A checked prefix forest together with the smaller donors suffices for
optimality. The first six heights and the short widths use the universal
boundary proofs. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000

private theorem length_bound {l : List ℕ} (pos : ∀ i ∈ l, 0 < i) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at pos
    simp only [List.length_cons,List.sum_cons]
    have := ih pos.2
    omega

def start (b : Book) (x y : ℕ) :=
  verify b 65 [x,y] y (b.scheme.index.val+10-(x+y))

def Covered (b : Book) (g : ℕ) : Prop :=
  ∀ x y : ℕ, width (b.scheme.index.val+10) < x → 1 ≤ y → y ≤ x →
    x+y+5 ≤ b.scheme.index.val+10 → x < max 2 y+g → ∃ p, start b x y p = true

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem large {b : Book} (valid : b.Valid) {g : ℕ} (cover : Covered b g)
    {μ : YoungDiagram} (t : Tableau (b.scheme.index.val+10) μ)
    (height : 7 ≤ μ.colLen 0) (wide : width (b.scheme.index.val+10) < μ.rowLen 0)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+g) :
    Both (finiteSource b.scheme.index) μ := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (2+i))
  have rows : μ.rowLens = [μ.rowLen 0,μ.rowLen 1]++l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have mass := μ.sum_rowLens_eq_card
  have area : μ.card = b.scheme.index.val+10 := by simpa using (Fintype.card_congr t).symm
  rw [area,rows,List.sum_append] at mass
  simp only [List.sum_cons,List.sum_nil] at mass
  have add : 5 ≤ l.sum := by
    have H : ∀ i ∈ l, 0 < i := fun i hi => μ.pos_of_mem_rowLens i (by simp [rows,hi])
    have len : l.length = k := by simp [l]
    have low := length_bound H
    omega
  have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
  obtain ⟨p,hp⟩ := cover _ _ wide pos (μ.rowLen_anti 0 1 (by decide)) (by omega) thin
  have X : 3 ≤ μ.rowLen 0 := by unfold width at wide;split_ifs at wide <;>omega
  refine sound valid t height X rows (by omega) ?_ hp
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact μ.rowLen_anti _ _ (by omega)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem solved {b : Book} (valid : b.Valid) (s : Fin 49)
    (idx : b.scheme.index = stripIndex s) (lo : 18 ≤ (stripIndex s).val)
    (active : Eligible (stripIndex s)) (other : (stripIndex s).val+10 ≠ 61)
    (donor : Solved (stripDonor s)) (cover : Covered b (stripGap s)) : Solved (stripIndex s) := by
  refine strip_step s (donor _) ?_
  intro a μ t req height thin
  suffices Both (finiteSource (stripIndex s)) μ from
    ⟨(this true).2 _ _ t,(this false).2 _ _ t⟩
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete s (by omega) t three thin
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary s active.1 (by omega) t four thin
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary s active.1 (by omega) t five thin
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows s active.1 (by omega) t six thin
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ width ((stripIndex s).val+10)
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (by omega) active other t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by omega)⟩
  rw [←idx] at t short ⊢
  exact large valid cover t h (by omega) thin

#print axioms solved
end
end KiwiLean.S0047.FiniteCore.Prefix

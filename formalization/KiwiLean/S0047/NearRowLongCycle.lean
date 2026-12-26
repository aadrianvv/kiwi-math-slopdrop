import KiwiLean.S0047.FiniteEndpointCharacter

/-! Large cycles have at most one surviving Murnaghan–Nakayama child for a
partition close to the first row: a longer strip cannot avoid that row, and
its start and size determine its end. Off-row area does not increase. -/
namespace KiwiLean.S0047.NearRow
open Finset YoungDiagram
noncomputable section

abbrev depth (μ : YoungDiagram) := μ.card-μ.rowLen 0

private theorem bound_first (μ : YoungDiagram) : μ.rowLen 0≤μ.card := by
  have H := card_eq_sum_range_rowLen μ (N:=μ.colLen 0+1) (by omega)
  rw [Finset.sum_range_succ'] at H
  omega

theorem depth_mono {ν μ : YoungDiagram} (h : ν≤μ) : depth ν≤depth μ := by
  let m := ν.colLen 0 + μ.colLen 0
  have U:=card_eq_sum_range_rowLen μ (N:=m+1) (by dsimp [m];omega)
  have V:=card_eq_sum_range_rowLen ν (N:=m+1) (by dsimp [m];omega)
  rw [Finset.sum_range_succ'] at U V
  have P : (∑j∈range m,ν.rowLen (j+1))≤∑j∈range m,μ.rowLen (j+1) :=
    Finset.sum_le_sum (fun j _=>rowLen_le_of_le h (j+1))
  unfold depth
  omega

/-- The rim length outside the first row is bounded both by the number of
those boxes and by the hook starting at the first square of the second row. -/
abbrev gate (μ : YoungDiagram) := min (depth μ) (μ.rowLen 1 + μ.colLen 0 - 2)

theorem gate_mono {ν μ : YoungDiagram} (h : ν≤μ) : gate ν≤gate μ := by
  apply min_le_min (depth_mono h)
  have W:=rowLen_le_of_le h 1
  have H:=colLen_le_of_le h 0
  omega

private theorem edge_start {μ : YoungDiagram} {k : ℕ} (big : gate μ<k)
    {z : ℕ×ℕ} (hz : z∈endPairs μ.rowLens k) : z.1=0 := by
  have ed : rimEndpoint μ.rowLens k z.1 z.2 := (mem_filter.mp hz).2
  have hb : z.2<μ.rowLens.length := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
  rcases rim_of_endpoint μ hb ed with ⟨ν,_,H,R,A⟩
  by_contra nz
  have absent : 0∉μ.rimHookRows ν := by rw [R];intro h;exact nz (by have := (mem_Icc.mp h).1;omega)
  have E := rowLen_eq_of_notMem_rimHookRows H.le absent
  have V := bound_first ν
  have W := μ.rowLen_anti 1 z.1 (by omega)
  simp only [rimEndpoint,readRow_rowLens] at ed
  rw [length_rowLens] at hb
  unfold gate depth at big
  omega

/-- The assertion is at original diagram endpoints, not just integer candidates. -/
theorem unique_long_edge {μ : YoungDiagram} {k : ℕ} (big : gate μ<k)
    {w z:ℕ×ℕ} (hw:w∈endPairs μ.rowLens k) (hz:z∈endPairs μ.rowLens k) : w=z := by
  obtain ⟨a,b⟩ := w
  obtain ⟨c,d⟩ := z
  have wa : a=0 := edge_start big hw
  have wc : c=0 := edge_start big hz
  subst a;subst c
  exact Prod.ext rfl (rimEndpoint_unique μ (mem_filter.mp hw).2 (mem_filter.mp hz).2)

/-- A long first cycle either kills the character or only changes the sign
of one lower-depth child of exactly the remaining size. -/
theorem long_step {q k : ℕ} {s : List ℕ} {μ : YoungDiagram}
    (size : μ.card=k+s.sum) (low : gate μ≤q) (big : q<k)
    (B : ℕ) (I : ∀ν : YoungDiagram,ν.card=s.sum → gate ν≤q → |mnRows ν.rowLens s|≤(B:ℤ)) :
    |mnRows μ.rowLens (k::s)|≤(B:ℤ) := by
  have V:= (mem_partitionRows _ _ _).mp (rowLens_in_partitionRows μ)
  rw [size] at V
  rw [mnRows_eq_sparse _ _ _ V,sparse_endpoints s size mnRows]
  by_cases ne : (endPairs μ.rowLens k).Nonempty
  · obtain ⟨z,hz⟩:=ne
    have E : endPairs μ.rowLens k={z} := by
      ext w
      simp only [mem_singleton]
      constructor
      · exact fun hw=>unique_long_edge (lt_of_le_of_lt low big) hw hz
      · rintro rfl;exact hz
    obtain ⟨ν,H,R,_,A⟩:=rim_of_endpoint μ (mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2) (mem_filter.mp hz).2
    rw [E,Finset.sum_singleton,H,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact I ν (by omega) ((gate_mono R.le).trans low)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty,abs_zero]
    exact Int.natCast_nonneg B

#print axioms unique_long_edge
#print axioms long_step
end
end KiwiLean.S0047.NearRow

import KiwiLean.R007.DiagramDegrees
import KiwiLean.R007.FrobeniusCells
import KiwiLean.R007.PivotNeighbours
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
/-! Necessity on the genuine graph: no loops loses k over the first k
vertices. Handshaking supplies the even area, including at the empty partition. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace KiwiLean.R007
open YoungDiagram Finset
def firstVerts {N k:ℕ}(h:k≤N):Finset (Fin N) := univ.map (Fin.castLEEmb h)
@[simp] theorem firstVerts_card {N k:ℕ}(h:k≤N):(firstVerts h).card=k := by simp [firstVerts]
theorem firstVerts_lt {N k:ℕ}(h:k≤N){i:Fin N}(hi:i∈firstVerts h):i.val<k := by
  obtain ⟨j,_,rfl⟩:=mem_map.mp hi
  exact j.isLt
theorem firstVerts_sum {N k:ℕ}(h:k≤N)(v:ℕ→ℕ):
    ∑i∈firstVerts h,v i.val=pref v k := by
  rw [firstVerts,Finset.sum_map]
  exact Fin.sum_univ_eq_sum_range v k
theorem capped_row_total (μ:YoungDiagram)(N k:ℕ)(hN:μ.colLen 0≤N):
    ∑i:Fin N,min k (μ.rowLen i.val)=colPrefix μ k := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>min k (μ.rowLen i))]
  have E:∑i∈range (μ.colLen 0),min k (μ.rowLen i) = ∑i∈range N,min k (μ.rowLen i) :=
    Finset.sum_subset (range_mono hN) (fun i _ h=>by rw [row_height_clear μ i (by simpa only [mem_range,not_lt] using h),Nat.min_zero])
  rw [←E]
  calc _ = ((columnParts μ.transpose).map (min k)).sum := by
              simp [columnParts,rowLens,Finset.sum_eq_multiset_sum,Finset.range_val,Multiset.range,List.map_map,Function.comp_def]
       _ = colPrefix μ k := by
              change cutHom k (columnParts μ.transpose)=colPrefix μ k
              rw [cut_columns,prefix_transpose]
theorem even_cuts_of_graph {μ:YoungDiagram}(graphical:IsGraphical μ):
    Even μ.card ∧ GraphicCuts μ := by
  obtain ⟨N,⟨G,HG⟩,clear⟩:=graphical
  have height:μ.colLen 0≤N:=by
    by_contra! h
    have H:=mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h : (N,0)∈μ)
    rw [clear N le_rfl] at H
    omega
  have dN:side μ≤N:=by
    by_cases h:side μ=0
    · simp [h]
    · exact (side_le_col μ (Nat.pos_of_ne_zero h)).trans height
  constructor
  · have total:∑i:Fin N,G.degree i=μ.card := by
      simp_rw [HG]
      exact (Fin.sum_univ_eq_sum_range μ.rowLen N).trans (total_rows μ N height)
    exact ⟨G.edgeFinset.card,by rw [←total,G.sum_degrees_eq_twice_card_edges,two_mul]⟩
  · intro k kd
    let s:=firstVerts (kd.trans dN)
    have S:s.card=k:=firstVerts_card _
    have full (i:Fin N)(hi:i∈s):s.card≤G.degree i := by
      rw [S,HG]
      exact kd.trans (side_le_row μ ((firstVerts_lt _ hi).trans_le kd))
    have top:=top_cut G s full
    rw [S] at top
    simp_rw [HG] at top
    rw [firstVerts_sum,capped_row_total _ _ _ height] at top
    exact top
#print axioms even_cuts_of_graph
end KiwiLean.R007
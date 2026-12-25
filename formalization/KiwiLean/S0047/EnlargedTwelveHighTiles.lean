import KiwiLean.S0047.EnlargedTwelveBandOrder
import KiwiLean.S0047.EnlargedTwelveHighBands
import KiwiLean.S0047.EnlargedTileTemplate

/-! A single marked-tile certificate covers the adaptive long bands and
the explicit small corners. There are only two further alternatives,
the direct column cuts and the five-row cuts. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram

def Tiles (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (ps : List (ℕ × ℕ)) (x y : ℕ) (l lo : List ℕ),
    d ≤ 4 ∧ (ps.map Prod.fst).sum = 23 ∧ (ps.map Prod.snd).sum = 2*r ∧
    (ps.map (fun p => p.1+p.2)).sum = 23+2*r ∧
    (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d ∧ (p.2 ≠ 0 → p.1 = d) ∧ Even p.2) ∧
    (ps.map Prod.snd).countP (fun n => decide (0<n)) ≤ 8 ∧ Clearance ps ∧
    ((x+3)::(y+2)::l).Perm lo ∧ prefixFits μ lo ∧
    subColumnsCheck (ps.map (fun p => p.1+p.2)) (x::y::l) = true

private theorem width_of_cols {π ν : YoungDiagram} (cols : ∀ i, π.colLen i ≤ ν.colLen i) :
    π.rowLen 0 ≤ ν.rowLen 0 := by
  apply sub_width
  intro p h
  exact mem_iff_lt_colLen.mpr ((mem_iff_lt_colLen.mp h).trans_le (cols _))

private theorem check_inclusion {xs ys : List ℕ} (H : columnShape xs ≤ columnShape ys) :
    subColumnsCheck xs ys = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  rw [← columnShape_rowLen,← columnShape_rowLen]
  by_contra! h
  exact Nat.lt_irrefl _ (mem_iff_lt_rowLen.mp (H (mem_iff_lt_rowLen.mpr h)))

theorem band_tiles {μ : YoungDiagram} {r : ℕ} (B : packedBand μ r) : Tiles μ r := by
  obtain ⟨d,q,x,y,l,dp,du,qu,clear,eq,π,η,ν,inc,base,extra,total,cols,cap,ev,width,full⟩ := B
  let W := ν.rowLen 0
  let ps := (List.range W).map fun i => (π.colLen i,η.colLen i)
  have wp : π.rowLen 0 ≤ W := width_of_cols (ν:=ν) (by intro i;rw [cols];omega)
  have we : η.rowLen 0 ≤ W := width_of_cols (ν:=ν) (by intro i;rw [cols];omega)
  have first : columnShape (ps.map Prod.fst) = π := by
    simpa only [ps,List.map_map,Function.comp_def] using padded_shape π W wp
  have second : columnShape (ps.map Prod.snd) = η := by
    simpa only [ps,List.map_map,Function.comp_def] using padded_shape η W we
  have body : columnShape (ps.map (fun p => p.1+p.2)) = ν := by
    simpa only [ps,List.map_map,Function.comp_def,←cols] using padded_shape ν W le_rfl
  have size : (ps.map Prod.fst).sum = 23 := by rw [← columnShape_card,first,base]
  have count : (ps.map Prod.snd).countP (fun n => decide (0<n)) ≤ q := by
    rw [← columnShape_rowLen,second]; exact width
  have good : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d ∧ (p.2 ≠ 0 → p.1 = d) ∧ Even p.2 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have pos : 0 < ν.colLen i := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (List.mem_range.mp hi))
    rw [cols] at pos
    refine ⟨?_,cap i,fun h => full i (Nat.pos_of_ne_zero h),ev i⟩
    change 1 ≤ π.colLen i
    by_cases h : 0 < η.colLen i
    · exact (full i h).symm ▸ dp
    · omega
  obtain ⟨ts,P,A⟩ := band_order ps d q dp clear size (fun p h => (good p h).2.1) count
  have rhs := P.map Prod.snd
  have lhs := P.map (fun p => p.1+p.2)
  refine ⟨d,ts,x,y,l,μ.transpose.rowLens,du,(P.map Prod.fst).sum_eq.trans size,
    ?_,?_,fun p hp => good p (P.mem_iff.mp hp),?_,A,by rw [eq],?_,?_⟩
  · rw [rhs.sum_eq,←columnShape_card,second,extra]
  · rw [lhs.sum_eq,←columnShape_card,body,total]
  · rw [rhs.countP_eq];exact count.trans qu
  · intro j hj
    rw [get_rowLens,rowLen_transpose]
  · apply check_inclusion
    rw [perm_shape lhs,body]
    exact inc

theorem high_layout {μ : YoungDiagram} {r : ℕ}
    (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 28 ≤ rowPrefix μ 4) :
    Tiles μ r ∨ FreeColumns μ r ∨ FiveRows μ r := by
  obtain B|⟨ps,l,lo,cert,A⟩|D := high_allocations ru area H N high
  · exact Or.inl (band_tiles (pack_band B))
  · obtain ⟨base,extra,total,good,count,T⟩ := cert
    exact Or.inl ⟨3,ps,3,4,l,lo,by decide,base,extra,total,good,count,A,T⟩
  · exact Or.inr D

#print axioms band_tiles
#print axioms high_layout
end
end KiwiLean.S0047.TwelveResidual

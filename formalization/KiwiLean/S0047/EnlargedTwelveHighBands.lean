import KiwiLean.S0047.EnlargedTwelveHighPacking
import KiwiLean.S0047.EnlargedAdaptiveExactCorner
import KiwiLean.S0047.EnlargedBandSrcBandBandAllocation

/-! All index-twelve high nonhooks admit an actual allocation, including
radius zero. A long prefix gives a pair of nested cuts after reserving
the two leading columns. No lower bound on the prefix is needed at zero. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram

def BandData (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d q x y : ℕ) (l : List ℕ), 1 ≤ d ∧ d ≤ 4 ∧ q ≤ 8 ∧ d*q+7+d ≤ 23 ∧
    μ.transpose.rowLens = (x+3)::(y+2)::l ∧
    23 ≤ rowPrefix (columnShape (x::y::l)) d ∧ r ≤ bandCapacity (columnShape (x::y::l)) d q

def packedBand (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d q x y : ℕ) (l : List ℕ), 1 ≤ d ∧ d ≤ 4 ∧ q ≤ 8 ∧ d*q+7+d ≤ 23 ∧
    μ.transpose.rowLens = (x+3)::(y+2)::l ∧
    ∃ π η ν : YoungDiagram, ν ≤ columnShape (x::y::l) ∧
      π.card = 23 ∧ η.card = 2*r ∧ ν.card = 23+2*r ∧
      (∀ i, ν.colLen i = π.colLen i + η.colLen i) ∧
      (∀ i, π.colLen i ≤ d) ∧ (∀ i, Even (η.colLen i)) ∧ η.rowLen 0 ≤ q ∧
      (∀ i, 0 < η.colLen i → π.colLen i = d)

theorem pack_band {μ : YoungDiagram} {r : ℕ} (H : BandData μ r) : packedBand μ r := by
  obtain ⟨d,q,x,y,l,dp,du,qu,clear,orig,K,R⟩ := H
  exact ⟨d,q,x,y,l,dp,du,qu,clear,orig,band_subdiagram_allocation _ 23 r d q K clear R⟩

theorem band_data {μ : YoungDiagram} {r : ℕ} (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 28 ≤ rowPrefix μ 4) (branch : r = 0 ∨ LongBand μ r) : BandData μ r := by
  have P : 3 ≤ μ.colLen 0 := mem_iff_lt_colLen.mp H
  have Q : 2 ≤ μ.colLen 1 := mem_iff_lt_colLen.mp N
  have row : 1 < μ.rowLen 1 := mem_iff_lt_rowLen.mp N
  have width := row.trans_le (μ.rowLen_anti 0 1 (by decide))
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le width
  let l := (List.range k).map fun i => μ.colLen (2+i)
  have C : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::l := by
    rw [← true_columns,E,List.range_add,List.map_append,List.map_map];rfl
  let x := μ.colLen 0-3
  let y := μ.colLen 1-2
  have eq : μ.transpose.rowLens = (x+3)::(y+2)::l := by
    simpa only [x,y,Nat.sub_add_cancel P,Nat.sub_add_cancel Q] using C
  have orig : μ = columnShape ((x+3)::(y+2)::l) := by rw [←eq,Shape.original_columns]
  obtain rfl|⟨d,dp,du,cross,long⟩ := branch
  · have T := reserve_at x y l 4
    rw [←orig] at T
    exact ⟨4,3,x,y,l,by decide,by decide,by decide,by decide,eq,by omega,Nat.zero_le _⟩
  let q := chosenDepth 12 d
  obtain ⟨_,qu,clear⟩ := depth_ok (by decide : 10 ≤ 12) dp du
  refine ⟨d,q,x,y,l,dp,du,qu,clear,eq,?_,?_⟩
  · obtain W|⟨W,first,second⟩ := cross
    · have T := reserve_at x y l d
      rw [←orig] at T
      omega
    · have T := reserve_zero_loss (by unfold x;omega : d ≤ x) (by unfold y;omega : d ≤ y) l
      rw [← orig] at T
      exact T ▸ W
  · obtain good|bad := marked_capacity_alternative x y l r d q
    · exact good
    · rw [← sum_take_rows,eq] at long
      exact False.elim (Nat.not_le.mpr long bad)

theorem high_allocations {μ : YoungDiagram} {r : ℕ}
    (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 28 ≤ rowPrefix μ 4) :
    BandData μ r ∨ (∃ ps l lo, certified μ r ps l lo ∧ Clearance ps) ∨
      FreeColumns μ r ∨ FiveRows μ r := by
  by_cases zero : r = 0
  · exact Or.inl (band_data H N high (Or.inl zero))
  have rp : 0 < r := by omega
  obtain L|P|W|T|D := high_four_routes rp ru area H N high
  · exact Or.inl (band_data H N high (Or.inr L))
  · exact Or.inr (Or.inr (Or.inl (thin_columns rp ru area H N P)))
  · exact Or.inr (Or.inr (Or.inr W))
  · exact Or.inr (Or.inl T)
  · exact Or.inr (Or.inr (Or.inl (rigid_columns D)))

theorem twelve_dimensions {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    {μ : YoungDiagram} (t : Tableau n μ) :
    armRadius n ≤ 20 ∧ μ.card = 78+2*armRadius n := by
  have W := (index_radius_window hn).2 (by rw [hm])
  have E := index_decomposition hn
  rw [hm] at W E
  have size : μ.card = n := by simpa using (Fintype.card_congr t).symm
  exact ⟨by omega,size.trans E⟩

theorem high_integral {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    packedBand μ (armRadius n) ∨ (∃ ps l lo, certified μ (armRadius n) ps l lo ∧ Clearance ps) ∨
      packedColumns μ (armRadius n) ∨ packedRows μ (armRadius n) := by
  obtain ⟨ru,area⟩ := twelve_dimensions hn hm t
  rw [hm] at high
  obtain B|T|C|W := high_allocations ru area H N high
  · exact Or.inl (pack_band B)
  · exact Or.inr (Or.inl T)
  · exact Or.inr (Or.inr (Or.inl (pack_columns C)))
  · exact Or.inr (Or.inr (Or.inr (pack_rows area W)))

#print axioms high_allocations
#print axioms high_integral
end
end KiwiLean.S0047.TwelveResidual

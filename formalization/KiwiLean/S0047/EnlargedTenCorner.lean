import KiwiLean.S0047.EnlargedTenFlexibleReserve

/-! The two leading columns can always be left untouched by the
depth-four reserve if it failed in its original position. In the
narrower three-row crossing, the analogous move protects three. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked TwelveResidual YoungDiagram

def Corner (μ : YoungDiagram) (r : ℕ) : Prop :=
  μ.rowLen 0 ≤ 18 ∧ μ.colLen 0 ≤ 2*r+3 ∧ μ.colLen 0 + μ.colLen 1 ≤ 2*r+9 ∧
  4 ≤ μ.colLen 1 ∧ 3 ≤ μ.colLen 2 ∧ 2 ≤ μ.colLen 3

theorem corner {μ : YoungDiagram} {r : ℕ}
    (rp : 5 ≤ r) (ru : r ≤ 17) (size : μ.card = 55+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 24 ≤ rowPrefix μ 4) :
    Flexible μ r ∨ Direct μ r ∨ Corner μ r := by
  by_cases wide : 20 ≤ μ.rowLen 0
  · obtain B|D := wide_routes rp ru size wide H N
    · exact Or.inl B.flexible
    · exact Or.inr (Or.inl D)
  by_cases band : Flexible μ r
  · exact Or.inl band
  have P : rowPrefix μ 1 = μ.rowLen 0 := by simp [rowPrefix]
  have W : rowPrefix μ 1 ≤ 19 := by omega
  have bound := (original (r:=r) (by decide : 1 ≤ 4) le_rfl (by decide : 2 ≤ 8)
    (by decide) H N (Or.inl high)).resolve_left band
  have B := corner_bound (by decide : 0 < 1) W 2
  have C := corner_bound (by decide : 0 < 1) W 3
  have D := corner_bound (by decide : 0 < 1) W 1
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
    at bound B C D
  have h0 := μ.colLen_anti 0 1 (by decide)
  have h1 := μ.colLen_anti 1 2 (by decide)
  have X : 3 ≤ μ.colLen 2 := by omega
  have pos : 0 < μ.colLen 3 := by
    have M := prefix_weight_antitone μ 1 4 (by decide)
    exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 3 < μ.rowLen 0))
  have Y : 2 ≤ μ.colLen 3 := by omega
  have lack : roomAt 4 ((List.range 2).map μ.colLen) < r := by
    by_contra! h
    exact band (shifted (by decide) le_rfl (by decide) (by decide) X Y (Or.inl high) h)
  change (μ.colLen 0-4)/2+((μ.colLen 1-4)/2+0) < r at lack
  have top : μ.colLen 0 ≤ 2*r+3 := by omega
  have tall : 4 ≤ μ.colLen 0 := by
    have T := corner_bound (by decide : 0 < 1) W 0
    simp only [rowPrefix,Finset.sum_range_zero] at T
    omega
  have Q : 2 ≤ μ.colLen 1 := mem_iff_lt_colLen.mp N
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le
    ((mem_iff_lt_rowLen.mp N).trans_le (μ.rowLen_anti 0 1 (by decide)))
  let l := (List.range k).map fun i => μ.colLen (2+i)
  let x := μ.colLen 0-3
  let y := μ.colLen 1-2
  have eq : μ.transpose.rowLens = (x+3)::(y+2)::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    simp only [x,y,Nat.sub_add_cancel (by omega : 3 ≤ μ.colLen 0),Nat.sub_add_cancel Q]
    rfl
  by_cases small : OAI.UniversalTensorSquare.bandCapacity (columnShape (x::y::l)) 1 8 < r
  · exact Or.inr (Or.inl (direct_of_room rp ru size H N eq small))
  have orig : μ = columnShape ((x+3)::(y+2)::l) := by rw [←eq,Shape.original_columns]
  have W' : μ.rowLen 0 ≤ 18 := by
    by_contra! hw
    have R := reserve_zero_loss (by unfold x;omega : 1 ≤ x) (by unfold y;omega : 1 ≤ y) l
    rw [←orig,P] at R
    exact band (Band.flexible ⟨x,y,l,orig,by omega,by omega⟩)
  have narrower := corner_bound (by decide : 0 < 1) (by omega : rowPrefix μ 1 ≤ 18) 1
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
    at narrower
  exact Or.inr (Or.inr ⟨W',top,by omega,by omega,X,Y⟩)

theorem third_corner {μ : YoungDiagram} {r : ℕ} (ru : r ≤ 17) (size : μ.card = 55+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (small : rowPrefix μ 2 ≤ 18) (cross : 19 ≤ rowPrefix μ 3) :
    Flexible μ r ∨
      (μ.colLen 0 + μ.colLen 1 + μ.colLen 2 ≤ 2*r+10 ∧ 8 ≤ μ.colLen 3 ∧ 6 ≤ μ.colLen 4) ∨
      2*r+3 < μ.colLen 0 := by
  by_cases band : Flexible μ r
  · exact Or.inl band
  by_cases top : 2*r+3 < μ.colLen 0
  · exact Or.inr (Or.inr top)
  have A := corner_bound (by decide : 0 < 2) small 1
  have B := corner_bound (by decide : 0 < 2) small 3
  have C := corner_bound (by decide : 0 < 2) small 4
  have h0 := μ.colLen_anti 0 1 (by decide)
  have h1 := μ.colLen_anti 1 2 (by decide)
  have h2 := μ.colLen_anti 2 3 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
    at A B C
  have bound := (original (r:=r) (by decide : 1 ≤ 3) (by decide) (by decide : 3 ≤ 8)
    (by decide) H N (Or.inr ⟨cross,by omega,by omega⟩)).resolve_left band
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
    at bound
  have X : 6 ≤ μ.colLen 3 := by omega
  have Y : 5 ≤ μ.colLen 4 := by omega
  have lack : roomAt 3 ((List.range 3).map μ.colLen) < r := by
    by_contra! h
    exact band (shifted (by decide) (by decide) (by decide) (by decide)
      (by omega : 3 ≤ μ.colLen 3) (by omega : 2 ≤ μ.colLen 4) (Or.inr ⟨cross,X,Y⟩) h)
  change (μ.colLen 0-3)/2+((μ.colLen 1-3)/2+((μ.colLen 2-3)/2+0)) < r at lack
  exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)

#print axioms corner
#print axioms third_corner
end
end KiwiLean.S0047.TenWide

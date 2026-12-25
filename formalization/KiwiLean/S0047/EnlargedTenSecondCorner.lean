import KiwiLean.S0047.EnlargedTenCorner

/-! A failed two-row crossing leaves at least 42 cells after the first
five columns. In particular it leaves more than the original reserve
bound, which only certifies 37. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked TwelveResidual YoungDiagram

private theorem after (μ : YoungDiagram) (j w : ℕ) (width : μ.rowLen 0 ≤ w) :
    μ.card+μ.colLen j*j ≤ rowPrefix μ.transpose j+w*μ.colLen j := by
  have B : rowPrefix μ (μ.colLen j) ≤ w*μ.colLen j := by
    unfold rowPrefix
    calc
      _ ≤ ∑ _ ∈ Finset.range (μ.colLen j), w :=
        Finset.sum_le_sum (fun i _ => (μ.rowLen_anti 0 i (Nat.zero_le _)).trans width)
      _ = _ := by simp [Nat.mul_comm]
  have C := corner_equality μ j
  omega

theorem second_corner {μ : YoungDiagram} {r : ℕ} (ru : r ≤ 17)
    (size : μ.card = 55+2*r) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (cross : 19 ≤ rowPrefix μ 2) (C : Corner μ r) :
    Flexible μ r ∨
      rowPrefix μ.transpose 5 ≤ 2*r+13 ∧ 4 ≤ μ.colLen 5 ∧
      (rowPrefix μ 2 ≤ 23 → 7 ≤ μ.colLen 5) := by
  by_cases band : Flexible μ r
  · exact Or.inl band
  obtain ⟨width,_,_,tall,_⟩ := C
  have top : 24 ≤ rowPrefix μ 2 ∨ 5 ≤ μ.colLen 0 := by
    by_cases small : μ.colLen 0 ≤ 4
    · have R := rowPrefix_eq_card μ small
      have W := prefix_weight_antitone μ 2 4 (by decide)
      omega
    · omega
  have weak := (original (r:=r) (by decide : 1 ≤ 2) (by decide) (by decide : 5 ≤ 8)
    (by decide) H N (by rcases top with w|t;exact Or.inl w;exact Or.inr ⟨cross,t,tall⟩)).resolve_left band
  have A := after μ 5 18 width
  have B := after μ 6 18 width
  rw [rowPrefix_succ,rowLen_transpose] at B
  have F := last_row_bound μ.transpose 5
  rw [rowLen_transpose] at F
  have X : 3 ≤ μ.colLen 5 := by omega
  have Y : 2 ≤ μ.colLen 6 := by omega
  have move : 24 ≤ rowPrefix μ 2 ∨
      19 ≤ rowPrefix μ 2 ∧ 5 ≤ μ.colLen 5 ∧ 4 ≤ μ.colLen 6 := by
    by_cases large : 24 ≤ rowPrefix μ 2
    · exact Or.inl large
    have T := corner_bound (by decide : 0 < 2) (by omega : rowPrefix μ 2 ≤ 23) 5
    have U := corner_bound (by decide : 0 < 2) (by omega : rowPrefix μ 2 ≤ 23) 6
    rw [rowPrefix_succ,rowLen_transpose] at U
    exact Or.inr ⟨cross,by omega,by omega⟩
  have lack : roomAt 2 ((List.range 5).map μ.colLen) < r := by
    by_contra! h
    exact band (shifted (by decide) (by decide) (by decide) (by decide) X Y move h)
  have strong : rowPrefix μ.transpose 5 ≤ 2*r+13 := by
    have T := roomAt_total ((List.range 5).map μ.colLen) 2
    have E : ((List.range 5).map μ.colLen).sum = rowPrefix μ.transpose 5 := by
      unfold rowPrefix
      rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
      simp only [rowLen_transpose]
    rw [E,List.length_map,List.length_range] at T
    omega
  refine Or.inr ⟨strong,by omega,?_⟩
  intro small
  have T := corner_bound (by decide : 0 < 2) small 5
  omega

def Remainder (μ : YoungDiagram) (r : ℕ) : Prop :=
  Corner μ r ∧
    ((19 ≤ rowPrefix μ 2 ∧ rowPrefix μ.transpose 5 ≤ 2*r+13 ∧
      4 ≤ μ.colLen 5 ∧ (rowPrefix μ 2 ≤ 23 → 7 ≤ μ.colLen 5)) ∨
     (rowPrefix μ 2 ≤ 18 ∧ 19 ≤ rowPrefix μ 3 ∧
      μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 2*r+10 ∧ 8 ≤ μ.colLen 3 ∧ 6 ≤ μ.colLen 4) ∨
     (μ.rowLen 0 = 6 ∧ μ.rowLen 1 = 6 ∧ μ.rowLen 2 = 6 ∧ μ.rowLen 3 = 6))

theorem ten_routes {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    Flexible μ (armRadius n) ∨ Direct μ (armRadius n) ∨ Remainder μ (armRadius n) := by
  have W := (index_radius_window hn).2 (by rw [hm])
  have E := index_decomposition hn
  rw [hm] at W E high
  change n = 55+2*armRadius n at E
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans E
  have ru : armRadius n ≤ 17 := by omega
  obtain B|D|C := corner (by omega) ru size H N high
  · exact Or.inl B
  · exact Or.inr (Or.inl D)
  by_cases second : 19 ≤ rowPrefix μ 2
  · obtain B|L := second_corner ru size H N second C
    · exact Or.inl B
    · exact Or.inr (Or.inr ⟨C,Or.inl ⟨second,L⟩⟩)
  by_cases third : 19 ≤ rowPrefix μ 3
  · obtain B|L|F := third_corner ru size H N (by omega) third
    · exact Or.inl B
    · exact Or.inr (Or.inr ⟨C,Or.inr (Or.inl ⟨by omega,third,L⟩)⟩)
    · exact False.elim ((Nat.not_lt.mpr C.2.1) F)
  have A := μ.rowLen_anti 0 1 (by decide)
  have B := μ.rowLen_anti 1 2 (by decide)
  have D := μ.rowLen_anti 2 3 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at third high
  exact Or.inr (Or.inr ⟨C,Or.inr (Or.inr (by omega))⟩)

#print axioms second_corner
#print axioms ten_routes
end
end KiwiLean.S0047.TenWide

import KiwiLean.S0047.EnlargedTenWideActual
import KiwiLean.S0047.EnlargedTwelveClosedCorner

/-! Move the compulsory three-plus-two cells outside the active
columns. The marking then counts the full pair capacity of the true
prefix. Every permutation is transported back to the same target. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked
open TwelveResidual YoungDiagram

def Flexible (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d q x y : ℕ) (l : List ℕ), 1 ≤ d ∧ d ≤ 4 ∧ q ≤ 8 ∧ d*q+7+d ≤ 19 ∧
    μ = columnShape ((x+3)::(y+2)::l) ∧
    19 ≤ rowPrefix (columnShape (x::y::l)) d ∧ r ≤ bandCapacity (columnShape (x::y::l)) d q

theorem Band.flexible {μ : YoungDiagram} {r : ℕ} (H : Band μ r) : Flexible μ r := by
  obtain ⟨x,y,l,orig,cross,room⟩ := H
  exact ⟨1,8,x,y,l,by decide,by decide,by decide,by decide,orig,cross,room⟩

theorem shifted {μ : YoungDiagram} {r d q : ℕ} (dp : 1 ≤ d) (du : d ≤ 4)
    (qu : q ≤ 8) (clear : d*q+7+d ≤ 19)
    (X : 3 ≤ μ.colLen q) (Y : 2 ≤ μ.colLen (q+1))
    (cross : 24 ≤ rowPrefix μ d ∨
      19 ≤ rowPrefix μ d ∧ d+3 ≤ μ.colLen q ∧ d+2 ≤ μ.colLen (q+1))
    (room : r ≤ roomAt d ((List.range q).map μ.colLen)) : Flexible μ r := by
  let x := μ.colLen q-3
  let y := μ.colLen (q+1)-2
  let s := (List.range q).map μ.colLen
  have width : q+2 ≤ μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen (q+1)))
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le width
  let t := (List.range k).map fun i => μ.colLen (q+2+i)
  have orig : μ.transpose.rowLens = s++((x+3)::(y+2)::t) := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map,List.range_add,List.map_append,
      List.map_map,List.append_assoc]
    simp only [x,y,Nat.sub_add_cancel X,Nat.sub_add_cancel Y]
    rfl
  have perm (a b : ℕ) : (s++(a::b::t)).Perm (a::b::(s++t)) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      (List.perm_append_comm (l₁:=s) (l₂:=[a,b])).append_right t
  have shape : μ = columnShape ((x+3)::(y+2)::(s++t)) := by
    rw [←perm_shape (perm _ _),←orig,Shape.original_columns]
  refine ⟨d,q,x,y,s++t,dp,du,qu,clear,shape,?_,?_⟩
  · obtain W|⟨W,A,B⟩ := cross
    · have R := reserve_at x y (s++t) d
      rw [←shape] at R
      omega
    · have R := reserve_zero_loss (by unfold x;omega : d ≤ x) (by unfold y;omega : d ≤ y) (s++t)
      rw [←shape] at R
      exact R ▸ W
  · rw [←perm_shape (perm _ _)]
    apply le_trans _ (prefix_room_at ..)
    rw [List.take_left' (show s.length = q by simp [s])]
    exact room

theorem original {μ : YoungDiagram} {r d q : ℕ} (dp : 1 ≤ d) (du : d ≤ 4)
    (qu : q ≤ 8) (clear : d*q+7+d ≤ 19)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (cross : 24 ≤ rowPrefix μ d ∨
      19 ≤ rowPrefix μ d ∧ d+3 ≤ μ.colLen 0 ∧ d+2 ≤ μ.colLen 1) :
    Flexible μ r ∨ rowPrefix μ.transpose q ≤ 2*r+3+q*(d+1) := by
  have P : 3 ≤ μ.colLen 0 := mem_iff_lt_colLen.mp H
  have Q : 2 ≤ μ.colLen 1 := mem_iff_lt_colLen.mp N
  have width : 2 ≤ μ.rowLen 0 :=
    (mem_iff_lt_rowLen.mp N).trans_le (μ.rowLen_anti 0 1 (by decide))
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le width
  let l := (List.range k).map fun i => μ.colLen (2+i)
  have C : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map];rfl
  let x := μ.colLen 0-3
  let y := μ.colLen 1-2
  have eq : μ.transpose.rowLens = (x+3)::(y+2)::l := by
    simpa only [x,y,Nat.sub_add_cancel P,Nat.sub_add_cancel Q] using C
  have shape : μ = columnShape ((x+3)::(y+2)::l) := by rw [←eq,Shape.original_columns]
  obtain good|bad := marked_capacity_alternative x y l r d q
  · left
    refine ⟨d,q,x,y,l,dp,du,qu,clear,shape,?_,good⟩
    obtain W|⟨W,A,B⟩ := cross
    · have R := reserve_at x y l d
      rw [←shape] at R
      omega
    · have R := reserve_zero_loss (by unfold x;omega : d ≤ x) (by unfold y;omega : d ≤ y) l
      rw [←shape] at R
      exact R ▸ W
  · right
    rw [←sum_take_rows,eq]
    exact bad

#print axioms shifted
#print axioms original
end
end KiwiLean.S0047.TenWide

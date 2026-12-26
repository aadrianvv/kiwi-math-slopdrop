import KiwiLean.S0047.FiniteTwistPacket

/-! Masked bottom and top factors for a finite self-conjugate shape.
The bottom can retain any extra columns of heights one or two. -/
namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram ColumnLR Contraction Shape Finset
set_option maxHeartbeats 1500000

theorem col_read {s : List ℕ} (sort : s.SortedGE) (pos : ∀ i ∈ s, 0 < i) :
    (columnShape s).transpose.rowLens = s := by
  let A := ofRowLens s sort
  have E : A.rowLens = s := rowLens_ofRowLens_eq_self pos
  have S : rowsShape s = A := by rw [←E,rowsShape_rowLens]
  change (rowsShape s).rowLens = s
  rw [S,E]

theorem bounded {s : List ℕ} {D : ℕ} (le : ∀ i ∈ s, i ≤ D) :
    (columnShape s).colLen 0 ≤ D := by
  by_contra! h
  have H := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  have Z : s.countP (fun n => decide (D<n)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro n hn
    simp [le n hn]
  rw [columnShape_rowLen,Z] at H
  omega

theorem small_stair : columnShape [2,1] = staircase 2 := by
  apply eq_of_rows
  intro i
  rw [columnShape_rowLen,staircase_rowLen]
  simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]
  split_ifs <;>omega

theorem bottom {D w r a b : ℕ} {l v : List ℕ} (room : 2 ≤ D)
    (perm : l.Perm (v++[2,1])) (fit : ∀ i ∈ v, i ≤ 2) (sz : v.sum = r)
    (sum : a+b = 3) (ap : 0 < a) (rw' : r ≤ w) :
    a ≤ (layout (slimBottom (w:=w) a b r)).colLen 0 ∧
    ∃ p, Masked (bottomLetters 2 D) (columnShape l)
      (layout (slimBottom (w:=w) a b r)) p := by
  let τ := columnShape [a,b]
  let σ := columnShape v
  have st : (staircase 2).colLen 0 ≤ D := by rw [staircase_colLen];omega
  have tt : τ.card = (staircase 2).card := by simp [τ,columnShape_card,staircase_card,sum]
  let t := canonicalTableau τ tt
  have size : σ.card = r := by unfold σ;rw [columnShape_card,sz]
  have hh : σ.colLen 0 ≤ 2 := bounded fit
  rw [slim_bottom_split rw' a b]
  constructor
  · have row : 0 < (hAdd τ (rect 1 r)).rowLen (a-1) := by
      rw [hAdd_row]
      have h : (a-1)<a := by omega
      simp only [τ,columnShape_rowLen,List.countP_cons,decide_eq_true_eq,ite_eq_left h,List.countP_nil]
      omega
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr row)
    change a ≤ (hAdd τ (rect 1 r)).colLen 0
    omega
  rw [Marked.perm_shape perm,rev_append,small_stair]
  by_cases pos : 0 < σ.card
  · obtain ⟨p,hp⟩ := bottom_with_trivial (m:=2) (k:=2) (D:=D) (σ:=σ) (by decide)
      le_rfl st t pos hh (hh.trans room) (hAdd_bounded st (hh.trans room))
    rw [size] at hp
    exact ⟨p,hp⟩
  have E : hAdd (staircase 2) σ = staircase 2 := by
    apply eq_of_rows
    intro i
    have R : σ.rowLen 0 = 0 := by
      by_contra! h
      have P := (mem_iff_lt_rowLen.mpr (by omega : 0 < σ.rowLen 0))
      have Z : 0 < σ.card := Finset.card_pos.mpr ⟨(0,0),P⟩
      omega
    rw [hAdd_row]
    have := σ.rowLen_anti 0 i (Nat.zero_le _)
    omega
  have F : hAdd τ (rect 1 r) = τ := by
    apply eq_of_rows
    intro i
    rw [hAdd_row,rect_row]
    split <;>omega
  rw [E,F]
  exact bottom_cyclic_some (by decide : 1 ≤ 2) le_rfl st t

theorem merged {D x y : ℕ} (pos : 0 < y) (step : y < x) (fit : x ≤ D) :
    Packet D (y-1) x [x,y] [x+y] := by
  have room : (columnShape [x,y]).colLen 0 ≤ D := bounded (by simp;omega)
  refine ⟨room,?_⟩
  intro w V o bits counts
  have E : blockLoad V o [x+y].length = V o := by funext j;simp [blockLoad]
  have F : (∑j,V o j) = x+y := counts.1
  rw [E,layout_ones _ (bits o),F]
  let L : List (ℕ×ℕ) := List.replicate y (1,0) ++ List.replicate x (0,1)
  have A : inn L = rect 1 (y*1) := by
    apply eq_of_rows
    intro i
    simp [inn,L,columnShape_rowLen,rect_row,List.countP_replicate,List.countP_append]
  have B : wt L = rect 1 (x*1) := by
    apply eq_of_rows
    intro i
    simp [wt,L,columnShape_rowLen,rect_row,List.countP_replicate,List.countP_append]
  have C : out L = rect 1 (x+y) := by
    apply eq_of_rows
    intro i
    simp [out,L,columnShape_rowLen,rect_row,List.countP_replicate]
    split <;>omega
  have S : columnShape [x,y] = hAdd (rect y 1) (rect x 1) := rev_append [x] [y]
  rw [S] at room ⊢
  rw [←C]
  apply band_join (by omega : y ≤ x-1) (by omega) (by omega) L room
  · rw [A]
    exact band_rectangle (by omega) (by rw [rect_col];simp;omega)
  · rw [B]
    exact band_rectangle (by omega) (by rw [rect_col];simp;omega)

#print axioms bottom
#print axioms merged
end
end KiwiLean.S0047.FiniteCore.Twist

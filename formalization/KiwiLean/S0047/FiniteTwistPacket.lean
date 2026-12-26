import KiwiLean.S0047.FiniteRadiusBoundary

/-! A packet of source columns can be allocated to disjoint output
intervals. Each list entry in the demand requires one bit in exactly
that many slots. -/
namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram ColumnLR Contraction Shape Finset
set_option maxHeartbeats 1500000

def Packet (D a b : ℕ) (cols ds : List ℕ) : Prop :=
  (columnShape cols).colLen 0 ≤ D ∧
  ∀ {w : ℕ} (V : ℕ → Fin w → ℕ) (o : ℕ), (∀ i j, V i j ≤ 1) → Counts V o ds →
    Within D a b (columnShape cols) (layout (blockLoad V o ds.length))

theorem rectangle {D h b : ℕ} (pos : 0 < h*b) (fit : h ≤ D) :
    Packet D (h-1) h (List.replicate b h) [h*b] := by
  have room : (rect h b).colLen 0 ≤ D := by rw [rect_col];split <;>omega
  refine ⟨room,?_⟩
  intro w V o bits counts
  have E : blockLoad V o [h*b].length = V o := by funext j;simp [blockLoad]
  have F : (∑j,V o j) = h*b := counts.1
  rw [E,layout_ones _ (bits o),F]
  exact band_rectangle pos room

theorem counts_split {w : ℕ} {V : ℕ → Fin w → ℕ} {o : ℕ} {ds es : List ℕ}
    (H : Counts V o (ds++es)) : Counts V o ds ∧ Counts V (o+ds.length) es := by
  induction ds generalizing o with
  | nil => exact ⟨trivial,H⟩
  | cons d ds ih =>
    obtain ⟨P,Q⟩ := ih (o:=o+1) H.2
    exact ⟨⟨H.1,P⟩,by rw [List.length_cons,show o+(ds.length+1)=o+1+ds.length by omega];exact Q⟩

theorem rev_append (v u : List ℕ) :
    columnShape (v++u) = hAdd (columnShape u) (columnShape v) := by
  apply eq_of_rows
  intro i
  simp only [hAdd_row,columnShape_rowLen,List.countP_append,Nat.add_comm]

theorem Packet.stack {D a b c d : ℕ} {u v ds es : List ℕ}
    (upper : Packet D c d v es) (lower : Packet D a b u ds)
    (gap : b ≤ c) (low : a ≤ c) (high : b ≤ d) :
    Packet D a d (v++u) (es++ds) := by
  unfold Packet
  rw [rev_append]
  have room := hAdd_bounded lower.1 upper.1
  refine ⟨room,?_⟩
  intro w V o bits counts
  obtain ⟨P,Q⟩ := counts_split counts
  let L := joint (blockLoad V (o+es.length) ds.length) (blockLoad V o es.length)
  have A : Within D a b (columnShape u) (inn L) := by
    rw [show inn L = _ from joint_left ..]
    exact lower.2 V _ bits Q
  have B : Within D c d (columnShape v) (wt L) := by
    rw [show wt L = _ from joint_right ..]
    exact upper.2 V _ bits P
  have F : out L = layout (blockLoad V o (es++ds).length) := by
    dsimp only [L]
    rw [joint_out,List.length_append]
    congr 1
    funext j
    rw [block_append,Nat.add_comm]
  rw [←F]
  exact band_join gap low high L room A B

theorem adjacent {D h : ℕ} (hp : 2 ≤ h) (fit : h+1 ≤ D) :
    Packet D (h-1) (h+1) [h+1,h] [((2*h+1)+3)/4,((2*h+1)+2)/4,((2*h+1)+1)/4,(2*h+1)/4] := by
  have S : columnShape [h+1,h] = (ShortColumns.shape h 1).transpose :=
    (rev_append [h+1] [h]).trans (two_top_rects (by decide))
  have room : (ShortColumns.shape h 1).transpose.colLen 0 ≤ D := by
    rw [colLen_transpose,Balance.short_rowLen];simp;omega
  refine ⟨S.symm ▸ room,?_⟩
  intro w V o bits counts
  rw [S]
  apply band_adjacent hp _ _ room
  · have C : (∑j,V o j) = ((2*h+1)+3)/4 ∧ (∑j,V (o+1) j) = ((2*h+1)+2)/4 ∧
        (∑j,V (o+2) j) = ((2*h+1)+1)/4 ∧ (∑j,V (o+3) j) = (2*h+1)/4 ∧ True := counts
    rw [layout_size,block_mass]
    simp only [List.length_cons,List.length_nil,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,
      C.1,C.2.1,C.2.2.1,C.2.2.2.1]
    omega
  · exact layout_height _ (block_bounded _ _ _ bits)

#print axioms Packet.stack
#print axioms adjacent
end
end KiwiLean.S0047.FiniteCore.Twist

import KiwiLean.S0047.FiniteTripleMiddlePackets
import KiwiLean.S0047.EnlargedTwistedGap

/-! An unbalanced first colour forces an odd column in the gap-two packet. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 600000


theorem load_mass {w : ℕ} {V : ℕ → Fin w → ℕ} {o : ℕ} {ds : List ℕ}
    (H : Counts V o ds) : (∑j, blockLoad V o ds.length j) = ds.sum := by
  induction ds generalizing o with
  | nil => simp [blockLoad]
  | cons d ds ih =>
    rw [List.length_cons,Nat.add_comm ds.length]
    simp only [block_append,sum_add_distrib,ih (o:=o+1) H.2,List.sum_cons]
    simp [blockLoad,H.1]

theorem large_odd {w : ℕ} {V : ℕ → Fin w → ℕ} {o d : ℕ} {ds : List ℕ}
    (bits : ∀ i j, V i j ≤ 1) (counts : Counts V o (d::ds)) (more : ds.sum < d) :
    ∃ j, (blockLoad V o (d::ds).length j)%2=1 := by
  by_contra! no
  have P (j) : 2*V o j ≤ blockLoad V o (d::ds).length j := by
    have le : V o j ≤ blockLoad V o (d::ds).length j := by
      simpa only [blockLoad,Nat.add_zero] using (single_le_sum (f:=fun i => V (o+i) j) (fun i _ => Nat.zero_le _)
        (show 0 ∈ range (d::ds).length by simp))
    have := no j
    have := bits o j
    omega
  have H := sum_le_sum (s:=univ) (fun j _ => P j)
  rw [←mul_sum,counts.1,load_mass counts,List.sum_cons] at H
  omega

theorem gap_eight {ds : List ℕ} (size : ds.sum = 8) (short : ds.length ≤ 3) :
    Packet 64 7 19 [10,8] (10::ds) := by
  have S : columnShape [10,8] = (ShortColumns.shape 8 2).transpose :=
    (rev_append [8+2] [8]).trans (two_top_rects (e:=8) (s:=2) (by decide))
  have room : (ShortColumns.shape 8 2).transpose.colLen 0 ≤ 64 := by
    rw [colLen_transpose,Balance.short_rowLen];simp
  refine ⟨S.symm ▸ room,?_⟩
  intro w V o bits counts
  rw [S]
  apply band_gap_two (by decide : 1 ≤ 8) _ _ _ room
  · rw [layout_size,load_mass counts,List.sum_cons,size]
  · exact (layout_height _ (block_bounded _ _ _ bits)).trans (by simp only [List.length_cons];omega)
  · exact layout_odd _ (large_odd bits counts (by omega))

theorem gap_tops {ds : List ℕ} (size : ds.sum = 8) (short : ds.length ≤ 3) :
    Packet 64 5 19 [10,8,6] ((10::ds)++[6]) :=
  (gap_eight size short).stack (rectangle (h:=6) (b:=1) (by decide) (by decide))
    (by decide) (by decide) (by decide)

#print axioms gap_tops

end
end KiwiLean.S0047.FiniteCore.TripleCap

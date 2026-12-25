import KiwiLean.R404.RingChartPacketGrid
/-! Genuine finite packet families covering a fixed row. Coloring by the
integer index modulo K controls the total by 4K. No fixed bound on the
number of points per row, nor independence between overlapping tiles. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Finset MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
open scoped BigOperators
def gridInterval (a h H:ℝ)(j:ℕ):Set ℝ:=Icc (gridMark a h j-H) (gridMark a h j+H)
theorem true_grid_budget {V:Set Site}(D:Pointed V)(fin:V.Finite)(E F:Set Site){a h H:ℝ}
    (m K:ℕ)(kp:0<K)(width:2*H≤(K:ℝ)*h)(h0:0≤h)
    (fit:∀j<m,gridInterval a h H j⊆Icc 0 (2*π))
    (inside:∀j<m,rimPort D (gridInterval a h H j)⊆E)
    (quarter:(siteLaw critical).real (roomPortCross V E F)≤1/4):
    ∑j∈range m,(siteLaw critical).real (twoColorPacket D (gridInterval a h H j) F)≤4*(K:ℝ):=by
  let c:Fin m→Fin K:=fun j=>⟨j.val%K,Nat.mod_lt _ kp⟩
  have bound:=overlap_packet_price D fin E F (fun i:Fin m=>gridInterval a h H i.val) c
    (fun i=>fit _ i.isLt) (fun i j ord eqv=>grid_block_order kp width h0 ord (congrArg Fin.val eqv))
    (fun i=>inside _ i.isLt) quarter
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [Fintype.card_fin] using bound
#print axioms true_grid_budget
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

import KiwiLean.S0047.Middle27SparseBind
import KiwiLean.S0047.Middle27GenuineRead

/-! Degree 27 using the true 336-value sparse target bill and the degree-21
rectangle donor. No nonidentity source character is requested. -/
namespace KiwiLean.S0047.Middle27Sparse
open Finset YoungDiagram OAI.Saxl Shape Middle27Genuine TargetSquareFibers
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem true_two_column {α μ : YoungDiagram} (a : Tableau 27 α) (t : Tableau 27 μ)
    (hs : α.rowLens=sourceRows) (sc : α.transpose=α) (ht : μ.rowLens=targetRows)
    (p : Bool) : 0 < signedMultiplicity a t p := by
  let x := shortTarget 27 directEndpoint sourceRows
  have hx (g : Equiv.Perm (Fin 27)) : (x g.cycleType : ℂ)=(spechtRep a).character g := by
    simpa only [hs,x] using shortTarget_genuine a le_rfl directEndpoint (directEndpoint_correct 27) g
  have hy (g : Equiv.Perm (Fin 27)) : (y g.cycleType : ℂ)=(spechtRep t).character g := by
    simpa only [ht,actual_y] using shortTarget_genuine t le_rfl directEndpoint (directEndpoint_correct 27) g
  have X : x 0=12760912164000 := by decide +kernel
  have Y : y 0=2674440 := by decide +kernel
  have ordinary : dimFloor 27 (x 0) (y 0) (-25194) = 165276597299124395203191072000000 := by rw [X,Y];decide +kernel
  let F : ℤ := 9792669058287848556542080211520
  have lo : F < dimFloor 27 (x 0) (y 0) (-25194) := by rw [ordinary];decide
  refine true_sparse_fibres a t sc x y toy hx hy kept
    (Finset.filter_subset _ _) paid_row (-25194) lower_test (true_charge_le.trans_lt lo) ?_ p
  rw [true_unpaid,true_paid_energy,ordinary]
  refine lt_of_lt_of_le (b:=(165276597299124395203191072000000-F)^2) (by decide +kernel) ?_
  exact pow_le_pow_left₀ (by dsimp [F];decide) (sub_le_sub_left true_charge_le _) 2

#print axioms true_two_column
end
end KiwiLean.S0047.Middle27Sparse

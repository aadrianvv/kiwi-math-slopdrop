import KiwiLean.R404.RingRoughFreeConnected

/-! The averaged tests can be restricted simultaneously to
connected families, distinct walls, and strictly interior marks.
The common scaling integer and the underlying field remain shared. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query

theorem ConnectedAverages.generic (pay : ConnectedAverages) : GenericAverages := by
  intro ι _ F free
  have ok := pay.good free
  have lim : ∃ v, Tendsto (fun n => mass (panel F n)) atTop (𝓝 v) := by
    apply (panel_steady F ok).slow.sparse
    intro ε ep
    let δ := ε / (Fintype.card ι+1:ℝ)
    have dp : 0 < δ := by unfold δ;positivity
    have sm : Fintype.card ι * δ ≤ ε := by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq ?_
      exact mul_div_cancel₀ _ (by positivity)
    obtain ⟨K,kp,G,d,g⟩ :=
      ((eventually_gt_atTop (0:ℕ)).and (free_approx free ok dp)).exists
    obtain ⟨v,t⟩ := pay.limit d
    exact ⟨K,_,v,kp,t,g.mono fun _ h => (sum_cost F G _ _ h).trans sm⟩
  obtain ⟨v,t⟩ := lim
  exact ⟨v,t.cesaro.congr fun n => by rw [div_eq_inv_mul,total]⟩

theorem connected_iff : ConnectedAverages ↔ AveragePrices :=
  ⟨fun h => generic_iff.mp h.generic, fun h _ _ F d _ => generic_iff.mpr h F d.toFree⟩

#print axioms connected_iff
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

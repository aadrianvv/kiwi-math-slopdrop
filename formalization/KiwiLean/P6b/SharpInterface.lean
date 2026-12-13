import KiwiLean.P6b.SharpFromRecords
import KiwiLean.P6b.MovingEnvelope

/-! Express the graph-record result in the form used by the poset envelopes. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter Real
open scoped Topology
noncomputable section

theorem sharpAt_from_records {t : ℕ} {H : ℝ → ℝ} {p : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hsharp : RecordsSharp t H p) : Extremes.SharpAt t H p := by
  intro V _ _ _ G _ hn hp
  let g (j : ℕ) : GraphPoint := ⟨V j,inferInstance,inferInstance,inferInstance,G j,inferInstance⟩
  have hn' : Tendsto (fun j ↦ (g j).n) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (M:ℝ))] with j hj
    exact_mod_cast hj
  exact sharp_from_records h ht hl hu hsharp g hn' hp

#print axioms sharpAt_from_records
end
end KiwiLean.P6b

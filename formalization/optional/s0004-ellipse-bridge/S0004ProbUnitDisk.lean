import S0004ProbEndpoint

/-! Exact normalization to the *unit* disk and the usual unrestricted notion
of an ellipse. Dilation invariance of the actual n-sample event is shown with
all n Jacobian factors, not assumed as an affine-invariance hypothesis. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped Topology ENNReal Pointwise
open KiwiLean.S0004.IID
noncomputable section

/-- Literal manuscript benchmark: the same fixed unit disk for every K,
not the K-dependent equal-area disk. The only analytic assumption on K is
positive area; compactness, convexity and nonemptiness are in its type. -/
theorem ellipse_unit_disk_iid (k:ℕ) (K:PlanBody) (ha:0<bodyVolume K) (e:Plan≃ₗᵢ[ℝ]Plan) :
    polygonProb (k+4) (chartBody e K:Set Cart)≤polygonProb (k+4) (chartBody e unitDisk:Set Cart) ∧
    (polygonProb (k+4) (chartBody e K:Set Cart)=polygonProb (k+4) (chartBody e unitDisk:Set Cart) ↔ IsEllipse K) := by
  have h:=ellipse_maximizes_true_iid k K ha e
  have hd:0<bodyVolume (sameAreaDisk K):=by rwa [disk_area_eq]
  have hu:0<bodyVolume unitDisk:=by rw [unit_area]; exact Real.pi_pos
  have hp (B:PlanBody) (hB:0<bodyVolume B) : volume (chartBody e B:Set Cart)≠0:=by rw [chart_volume]; intro he; simp [bodyVolume,measureReal_def,he] at hB
  have eq:polygonProb (k+4) (chartBody e (sameAreaDisk K):Set Cart)=polygonProb (k+4) (chartBody e unitDisk:Set Cart):=by
    apply (ENNReal.toReal_eq_toReal_iff' (prob_finite _ _ (hp _ hd)) (prob_finite _ _ (hp _ hu))).mp
    rw [chart_score _ _ _ hd,chart_score _ _ _ hu,disk_score_is_unit _ K ha]
  rw [←eq];exact ⟨h.1,h.2.trans (areaEllipse_iff K ha)⟩

/-- A tuple size n≥4 rather than an additive parametrization. The geometry
and iid probability are unchanged by this minor arithmetic reindexing. -/
theorem ellipse_maximizes_all_samples (n:ℕ) (hn:4≤n) (K:PlanBody) (ha:0<bodyVolume K) (e:Plan≃ₗᵢ[ℝ]Plan) :
    polygonProb n (chartBody e K:Set Cart)≤polygonProb n (chartBody e unitDisk:Set Cart) ∧
    (polygonProb n (chartBody e K:Set Cart)=polygonProb n (chartBody e unitDisk:Set Cart) ↔ IsEllipse K) := by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hn
  simpa [hk,Nat.add_comm] using ellipse_unit_disk_iid k K ha e

#print axioms ellipse_maximizes_all_samples
end
end KiwiLean.S0004.Global

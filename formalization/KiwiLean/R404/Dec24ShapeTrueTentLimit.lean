import KiwiLean.R404.Dec24ShapeRemoveMarkedCutoff
import KiwiLean.R404.Dec24ShapeMarkedTentSums
import KiwiLean.R404.TentKernel

/-! Compact volume smoothing of the literal marked exact-volume fibers.
The readout is the same normalized atom used for exact conditioning. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric Finset
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology BigOperators

def markedVolumeTent (v r:ℝ) (rp:0<r) : ℝ→ᵇℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_,(tent_lipschitz v r).continuous⟩ r (by
    intro x y
    have H (s:ℝ):0≤tent v r s ∧ tent v r s≤r:=⟨le_max_left ..,max_le rp.le (sub_le_self _ dist_nonneg)⟩
    change dist (tent v r x) (tent v r y)≤r
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [(H x).1,(H x).2,(H y).1,(H y).2])

theorem true_marked_tent_limits {σ:Type*} [Nonempty σ] {lam T:ℝ} (P:σ→NearCriticalSpatialPath lam)
    (tail:SpatialFiniteTailBound P T) (good:∀L:ℝ,∃K≥L,GoodSpatialCutoff P K)
    {m:ℕ} (φ:Fin m→(ℝ×ℝ)→ᵇℝ≥0) {v r:ℝ} (vp:0<v) (rp:0<r) (rv:r<v/2) :
    ∃A:ℝ,∀b,Tendsto (fun R:ℝ=>
      ∑k∈Finset.range (⌊(2*v)*R^volumeExponent⌋₊+1),
        (R^(armExponent+volumeExponent)*markedAtom φ ((P b).p R) R k / R^volumeExponent)*
          tent v r ((k:ℝ)/R^volumeExponent)) atTop (𝓝 A) := by
  let f:=markedVolumeTent v r rp
  have far₁ : ∀u≤v/2,f u=0:=by
    intro z h; apply tent_eq_zero_of_far; rw [Real.dist_eq]
    exact (by linarith only [h,rv] : r ≤ -(z-v)).trans (neg_le_abs _)
  have far₂ : ∀u>2*v,f u=0:=by
    intro z h; apply tent_eq_zero_of_far; rw [Real.dist_eq]
    exact (by linarith only [h,rv,vp] : r≤z-v).trans (le_abs_self _)
  have up : 0≤2*v:=by positivity
  obtain ⟨A,hA⟩:=true_marked_mass_vague_tests P tail good φ f (half_pos vp) far₁ up far₂
  refine ⟨A, fun b=> (hA b).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R Rpos
  have ev : finiteShell (Set.univ : Set Config) clusterVolume=finiteClusterEvent := by simp [finiteShell,finiteClusterEvent]
  rw [←ev,marked_tent_sum φ ((P b).p R) Rpos f up far₂,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _=(_ * _ / _)*f _
  rw [Real.rpow_add Rpos]
  field_simp [(Real.rpow_pos_of_pos Rpos volumeExponent).ne']

#print axioms true_marked_tent_limits
end KiwiLean.R404.Triangular
end

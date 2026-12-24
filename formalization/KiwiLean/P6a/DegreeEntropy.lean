module

public import KiwiLean.P6a.DegreeEntropySample
public import KiwiLean.P6a.VolumeStatistic

/-! Regularized degree entropy for graphs with near-optimal volume. -/

@[expose] public section
namespace KiwiLean.P6a
open Filter Real

/-- Near-optimal volume forces the regularized degree entropy to be at
most the profile value up to any fixed positive error. -/
theorem volume_degree_entropy {h : ℝ → ℝ} (H : Scalar.Profile h) {p ε τ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      exp ((Fintype.card V:ℝ)*(-h p-δ)) ≤ gridVolume G → degreeEntropy τ G ≤ h p+ε := by
  let S : GraphStatistic := fun {_} _ _ G _ => degreeEntropy τ G
  refine volume_statistic H hp hp' S (a := h p) (B := -log τ) ?_ ?_ ?_ hε
  · intro V _ _ _ G _
    exact degreeEntropy_le G hτ
  · intro η hη
    have hl := (tendsto_const_nhds (x := 1/τ)).div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0,hl.eventually_le_const hη] with m hm h
    intro V _ _ _ G _
    rw [show 1 / τ / (m:ℝ) = 1 / (τ*m) by ring] at h
    exact (sub_le_sub_left h _).trans (degreeEntropy_sample G hτ hm)
  · intro η hη
    refine ⟨η,hη,?_⟩
    intro V _ _ _ G _ _ z hz hf hs
    exact degreeEntropy_le_of_feasible G hτ hz hf hs

end KiwiLean.P6a

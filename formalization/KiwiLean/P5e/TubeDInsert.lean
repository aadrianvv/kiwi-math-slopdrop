import KiwiLean.P5e.TubeDReserve

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open _root_.KiwiLean.P5e.Squash Metric

variable {v y z : Ambient d} {K : Set (Ambient d)} {p C₀ : ℝ} {μ : ℝ → Measure (Ambient d)}
    {C : Cone.Corridor K v p C₀ μ} {ε : ℝ}
    {τ : Path d → ℝ≥0∞} {A : Set (Path d)} {r : ℝ≥0} {x : Path d}

variable {σ : Path d → ℝ≥0∞}

/-- Raw (unscaled) displacement bound on the inserted path. -/
def confined (σ : Path d → ℝ≥0∞) (r : ℝ≥0) (e : ℝ) (x : Path d) :=
  ∀ t ≤ (σ x).toNNReal, ‖toEuclidean d (x t)‖ ≤ √(r:ℝ)*e

theorem inserted_location (hr : 0 < r)
    (hx : x ∈ reach τ v K r (closedBall z ε))
    (hf : confined σ r ε (fresh τ x))
    {s : ℝ≥0} (hs : s ≤ (σ (fresh τ x)).toNNReal) :
    location v r (x ((τ x).toNNReal+s)) ∈ closedBall z (2*ε) := by
  have hh : location v r (x (τ x).toNNReal) ∈ closedBall z ε := hx.2
  have he : location v r (x ((τ x).toNNReal+s)) - location v r (x (τ x).toNNReal) =
      (√(r:ℝ))⁻¹ • toEuclidean d (fresh τ x s) := by
    rw [location,location,← smul_sub,sub_sub_sub_cancel_right,fresh,shift_apply,map_sub]
  have hu : dist (location v r (x ((τ x).toNNReal+s))) (location v r (x (τ x).toNNReal)) ≤ ε := by
    have hr' : 0 < (r:ℝ) := hr
    rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀
      (by positivity)]
    exact hf _ hs
  rw [mem_closedBall,two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add hu (mem_closedBall.mp hh))

theorem reach_after (hk : Pointed K) (hr : 0 < r)
    (hx : x ∈ reach τ v K r (closedBall C.z C.η))
    (hσ : σ (fresh τ x) ≠ ∞)
    (hf : confined σ r C.η (fresh τ x)) :
    x ∈ reach (after τ σ) v K r C.H := by
  have ha : τ x < enter v K x := hx.1
  have ht := ne_top_of_lt ha
  have hu : after τ σ x ≠ ∞ := after_finite.mpr ⟨ht,hσ⟩
  have he : (after τ σ x).toNNReal = (τ x).toNNReal + (σ (fresh τ x)).toNNReal :=
    ENNReal.toNNReal_add ht hσ
  constructor
  · change after τ σ x < enter v K x
    by_contra! hle
    have hg := ne_top_of_le_ne_top hu hle
    have h₁ : (τ x).toNNReal ≤ (enter v K x).toNNReal := ENNReal.coe_le_coe.mp
      (by rw [ENNReal.coe_toNNReal ht,ENNReal.coe_toNNReal hg]; exact ha.le)
    have h₂ : (enter v K x).toNNReal ≤ (after τ σ x).toNNReal := ENNReal.coe_le_coe.mp
      (by rw [ENNReal.coe_toNNReal hg,ENNReal.coe_toNNReal hu]; exact hle)
    rw [he,add_comm] at h₂
    have hb := inserted_location hr hx hf (tsub_le_iff_right.mpr h₂)
    rw [add_tsub_cancel_of_le h₁] at hb
    exact C.exterior (C.start hb) (location_hit hk r hg)
  · change location v r (x (after τ σ x).toNNReal) ∈ C.H
    rw [he]
    exact C.start (inserted_location hr hx hf le_rfl)

/-- Once a prefix stop has succeeded while the outer process is alive,
its success is retained by the final finite mark. -/
theorem decided_at_exit {D : Set (Path d)}
    (ha : Decided τ A) (hs : ∀ x ∈ A, τ x < σ x) (hd : Decided σ D) :
    Decided σ (A ∩ D) := by
  refine ⟨ha.1.inter hd.1,fun x hx => ⟨(hd.2 x hx.2).1,fun y he => ?_⟩⟩
  have hl : (τ x).toNNReal ≤ (σ x).toNNReal := ENNReal.coe_le_coe.mp
    (by rw [ENNReal.coe_toNNReal (ha.2 _ hx.1).1,ENNReal.coe_toNNReal (hd.2 _ hx.2).1]
        exact (hs x hx.1).le)
  exact ⟨(ha.2 _ hx.1).2 y (fun s ht => he s (ht.trans hl)),(hd.2 _ hx.2).2 y he⟩

#print axioms reach_after

end
end KiwiLean.P5e.TubeD

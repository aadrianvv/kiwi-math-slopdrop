import KiwiLean.R033.PhysicalNearTighten
import KiwiLean.R033.TwoZonePrice
import KiwiLean.R033.ReverseOutsideFloor

/-! Uniform overlap at the reversed end. Positive association joins the
two exterior tests to the tightened interior on a single physical window.
The cost is relative to the *relaxed* event, even when its mass vanishes
as the width grows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Real KiwiLean.P4b KiwiLean.P4b.Gauss

theorem reverse_prefix_price (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {J L D : ℝ} (jp : 0 ≤ J) (lp : 0 ≤ L) (dp : 0 ≤ D)
    {e f : ℕ → ℝ} (he : ∀ j, e j ∈ Icc 0 1) (se : Summable e)
    (hf : ∀ j, 0 ≤ f j) (sf : Summable f) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
    ∀ (Q : PathLaw (windowKernel a b)) {ι κ η : Type}
      [Countable ι] [Countable κ] [Countable η] (t k : ι → ℝ) (u : κ → ℝ) (v : η → ℝ),
    (∀ i, a ≤ exp (t i) ∧ exp (t i) ≤ b) → (∀ i, 0 ≤ k i) →
    (∀ i, u i ∈ Icc (log a-J) (log a+L)) → (∀ i, v i ≤ log a-J) →
    r * Q.μ.real {w | ∀ i, Q.X (t i) w ≤ k i + f (distanceZone (t i) (log a))} ≤
      Q.μ.real ({w | ∀ i, Q.X (t i) w ≤ k i - e (distanceZone (t i) (log a))} ∩
        ({w | ∀ i, Q.X (u i) w ≤ -D} ∩
          {w | ∀ i, Q.X (v i) w ≤ exteriorWall (log a) (v i)})) := by
  obtain ⟨M,_,tight⟩ := physical_near_tighten
  obtain ⟨N,_,loose⟩ := two_zone_price
  obtain ⟨p,hp,outside⟩ := reverse_outward_floor F G jp lp dp
  let A := exp (-M * ∑' j, e j)
  let B := exp (N * ∑' j, f j)
  have ap : 0 < A := exp_pos _
  have bp : 0 < B := exp_pos _
  refine ⟨A*p/B, by positivity, ?_⟩
  intro a b ha hw Q ι κ η _ _ _ t k u v band kp hu hv
  have ab : a < b := by linarith only [ha,hw]
  have low := tight ha hw Q t k (log a) (log a) e he se band kp
  simp only [nearZone,min_self] at low
  let y : κ ⊕ η → ℝ := Sum.elim u v
  let d : κ ⊕ η → ℝ := Sum.elim (fun _ => -D) (fun i => exteriorWall (log a) (v i))
  have eq : {w | ∀ i, Q.X (y i) w ≤ d i} =
      {w | ∀ i, Q.X (u i) w ≤ -D} ∩ {w | ∀ i, Q.X (v i) w ≤ exteriorWall (log a) (v i)} := by
    ext w
    constructor
    · intro h
      exact ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
    · intro h i
      cases i with
      | inl i => exact h.1 i
      | inr j => exact h.2 j
  have join := KiwiLean.R007.Gaussian.countable_association Q.gaussian Q.meas Q.mean
    (window_cov_nonneg ab Q) t y (fun i => k i - e (distanceZone (t i) (log a))) d
  rw [eq] at join
  refine le_trans ?_ ((mul_le_mul low (outside ha hw Q u v hu hv) hp.le measureReal_nonneg).trans join)
  have upper := loose ha hw Q t k (log a) (log a) f hf sf band kp
  let m := Q.μ.real {w | ∀ i, Q.X (t i) w ≤ k i}
  apply le_trans (b := A*p/B * (B*m))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ upper
    apply measureReal_mono _ (measure_ne_top Q.μ _)
    intro w h i
    exact (h i).trans (le_add_of_nonneg_right (hf _))
  · change A*p/B * (B*m) ≤ A*m*p
    exact le_of_eq (by field_simp)

#print axioms reverse_prefix_price
end KiwiLean.R033

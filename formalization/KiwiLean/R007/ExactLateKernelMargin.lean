import KiwiLean.R007.ExactCanonicalLateKernel

/-! All dyadic meshes have the same modulus in the barrier margin. This
allows the margin to be chosen before the number of cuts in the discrete
two-pin bracket. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace

variable {a b : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem finite_late_kernel_labels (p : 0 < a) (h : a < b)
    (J : FourWing a b →ₗᵢ[ℝ] Lp ℝ 2 P) (q : Arrival) (m : ℕ) (r : ℝ)
    {T : Type} (lab : T → Bool × Option (Fin (2 ^ m + 1))) (onto : Function.Surjective lab) :
    let t := uniformKnot a b (2 ^ m)
    finiteLateKernel p h J q m r =
      arrivalWeight a b q * P.real {w | ∀ i, 0 ≤ pinnedTest J (truePin p h.le)
        (fun i => criterion p h.le (lab i).1 (meshWall t (lab i).2).probe.load
          (meshWall t (lab i).2).probe.cont) (arrivalPin b q)
        (fun i => arrivalWall t q (lab i) - r) w i} := by
  intro t
  apply congrArg (fun E : Set Ω => arrivalWeight a b q * P.real E)
  ext w
  change (∀ i, 0 ≤ actualCutValue p h.le J q r (innerCutLabel t i) w) ↔ _
  rw [onto.forall (p := fun i => 0 ≤ actualCutValue p h.le J q r (innerCutLabel t i) w)]
  apply forall_congr'; intro i; rw [physical_label_common p h.le J q r t lab i w]

theorem finite_late_kernel_margin (p : 0 < a) (h : a < b)
    (J : FourWing a b →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ v, HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊ ^ 2)) P) (q : Arrival) (m : ℕ) (r : ℝ) :
    let κ := ‖freeWing (wing p h.le (fun _ => 1) continuous_const)‖ * (min 1 a / 2)
    |finiteLateKernel p h J q m r - finiteLateKernel p h J q m 0| ≤
      arrivalWeight a b q * (2 * |r| / κ) := by
  intro κ
  let T := Bool × Option (Fin (2 ^ m + 1))
  let t := uniformKnot a b (2 ^ m)
  let W := fun i : T => (meshWall t i.2).probe
  have lower (i : T) (v : ℝ) (hv : v ∈ Icc a b) : min 1 a ≤ (W i).load v := by
    apply (meshWall t i.2).lower _ hv.1
    rcases E : i.2 with _|k
    · simp [meshWall, LateWall.admissible]
    · exact (uniform_grid_mem h.le (pow_pos (by decide : 0 < (2 : ℕ)) m) k).1
  have ep := abs_nonneg r
  have H := two_pinned_wall_stability p h J law (fun i : T => i.1) (fun i => (W i).load)
    (fun i => (W i).cont) (lt_min zero_lt_one p) lower (arrivalPin b q) (arrivalPin b q)
    (fun i => arrivalWall t q i - r) (fun i => arrivalWall t q i - 0) ep
    (by
      intro i
      rw [add_sub_add_right_eq_sub, sub_zero, sub_right_comm, sub_self, zero_sub, abs_neg])
  rw [finite_late_kernel_labels p h J q m r (@id T) Function.surjective_id,
      finite_late_kernel_labels p h J q m 0 (@id T) Function.surjective_id,
      ← mul_sub, abs_mul, abs_of_pos (arrival_weight_pos p h q)]
  exact mul_le_mul_of_nonneg_left H (arrival_weight_pos p h q).le

theorem finite_late_margin_choice (p : 0 < a) (h : a < b)
    (J : FourWing a b →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ v, HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊ ^ 2)) P) (q : Arrival)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m in atTop,
      |finiteLateKernel p h J q m r - actualLateKernel p h J q| < ε ∧
      |finiteLateKernel p h J q m (-r) - actualLateKernel p h J q| < ε := by
  let κ := ‖freeWing (wing p h.le (fun _ => 1) continuous_const)‖ * (min 1 a / 2)
  have D : Tendsto (fun r : ℝ => arrivalWeight a b q * (2 * |r| / κ)) (𝓝 0) (𝓝 0) := by
    have H : Continuous (fun r : ℝ => arrivalWeight a b q * (2 * |r| / κ)) := by fun_prop
    simpa only [abs_zero, mul_zero, zero_div] using H.tendsto 0
  obtain ⟨r, hr, rp⟩ := ((D.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
    (gt_mem_nhds (half_pos ep)) |>.and self_mem_nhdsWithin).exists
  refine ⟨r, rp, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (canonical_finite_kernel_limit p h J q)
    (ε / 2) (half_pos ep)] with m hm
  rw [Real.dist_eq] at hm
  have plus := finite_late_kernel_margin p h J law q m r
  have minus := finite_late_kernel_margin p h J law q m (-r)
  rw [abs_neg] at minus
  constructor
  · exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (plus.trans_lt hr) hm).trans_eq
      (add_halves ε))
  · exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (minus.trans_lt hr) hm).trans_eq
      (add_halves ε))

#print axioms finite_late_margin_choice
end KiwiLean.R007.BlockFourier.MacroBridge

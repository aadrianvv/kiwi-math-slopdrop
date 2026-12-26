import KiwiLean.R033.ForwardCapFloor
import KiwiLean.R033.ReverseEnvelope
import KiwiLean.R033.PrefixClock

/-! A common event combining the tightened inner wall and the forward
cap has positive relative mass against all relaxed inner walls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss

theorem forward_prefix_price (F : FBM.{0} (1/2)) (L : ℝ) {C D : ℝ} (cn : 0 ≤ C) (dn : 0 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
    ∀ (Q : PathLaw (windowKernel a b)) {ι κ : Type} [Countable ι] [Countable κ]
      (t k : ι → ℝ) (u : κ → ℝ), (∀ i, a ≤ exp (t i) ∧ exp (t i) ≤ b) →
      (∀ i, 0 ≤ k i) → (∀ i, log b-L ≤ u i) →
    r * Q.μ.real {w | ∀ i, Q.X (t i) w ≤ k i + reverseEnvelope D (log b) (t i)} ≤
      Q.μ.real ({w | ∀ i, Q.X (t i) w ≤ k i - prefixCoat D (1/2) (log b) (t i)} ∩
        {w | ∀ i, Q.X (u i) w ≤ forwardCap (log b) C (u i)}) := by
  let f := fun j : ℕ => D * exp (-(1/2:ℝ)) ^ j
  have fp (j) : 0 ≤ f j := mul_nonneg dn (pow_nonneg (exp_pos _).le _)
  have sf : Summable f :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))).mul_left _
  let e := fun j => min 1 (f j)
  have he (j) : e j ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (fp j),min_le_left _ _⟩
  have se : Summable e := Summable.of_nonneg_of_le (fun j => (he j).1)
    (fun j => min_le_right _ _) sf
  obtain ⟨M,_,tight⟩ := physical_near_tighten
  obtain ⟨N,_,loose⟩ := two_zone_price
  obtain ⟨p,hp,outside⟩ := forward_cap_floor F L cn
  let A := exp (-M * ∑' j, e j)
  let B := exp (N * ∑' j, f j)
  have ap : 0 < A := exp_pos _
  have bp : 0 < B := exp_pos _
  refine ⟨A*p/B,by positivity,?_⟩
  intro a b ha hw Q ι κ _ _ t k u band kp hu
  have ab : a < b := by linarith only [ha,hw]
  have low := tight ha hw Q t k (log b) (log b) e he se band kp
  simp only [nearZone,min_self] at low
  have join := KiwiLean.R007.Gaussian.countable_association Q.gaussian Q.meas Q.mean
    (window_cov_nonneg ab Q) t u (fun i => k i - e (distanceZone (t i) (log b)))
    (fun i => forwardCap (log b) C (u i))
  have bound (i) : reverseEnvelope D (log b) (t i) ≤ f (distanceZone (t i) (log b)) :=
    mul_le_mul_of_nonneg_left (zone_wall_upper (by norm_num) _ _) dn
  refine le_trans ?_ (((mul_le_mul low (outside ha hw Q u hu) hp.le measureReal_nonneg).trans
    join).trans (measureReal_mono ?_ (measure_ne_top Q.μ _)))
  · have upper := loose ha hw Q t k (log b) (log b) f fp sf band kp
    let m := Q.μ.real {w | ∀ i, Q.X (t i) w ≤ k i}
    apply le_trans (b := A*p/B * (B*m))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ upper
      apply measureReal_mono _ (measure_ne_top Q.μ _)
      intro w h i
      exact (h i).trans ((add_le_add_right (bound i) _).trans (le_add_of_nonneg_right (fp _)))
    change A*p/B * (B*m) ≤ A*m*p
    exact le_of_eq (by field_simp)
  intro w h
  exact ⟨fun i => (h.1 i).trans (sub_le_sub_left (min_le_min_left _ (bound i)) _),h.2⟩

#print axioms forward_prefix_price
end KiwiLean.R033

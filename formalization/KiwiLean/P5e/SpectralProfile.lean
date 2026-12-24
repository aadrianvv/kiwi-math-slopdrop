import KiwiLean.P5e.SpectralBall
import KiwiLean.P5e.ConeDual
import KiwiLean.P5e.ConeCorridor

/-! Scale-stable properties of bounded nonnegative profiles, allowing
bounds to depend on the profile. The geometric decay and interior
Harnack estimates will not depend on these individual bounds. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def avg (f : E → ℝ) (z : E) (r : ℝ) :=
  ∫ u : Surface E, f (z+r • u.val) ∂angle E

structure Profile (K : Set E) (f : E → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  zero : ∀ x ∈ K, f x = 0
  bdd : ∃ M : ℝ, ∀ x, f x ≤ M
  sub : ∀ z r, 0 < r → closedBall z r ⊆ closedBall (0:E) 2 → f z ≤ avg f z r
  mean : ∀ z r, 0 < r → closedBall z r ⊆ closedBall (0:E) 2 →
    closedBall z r ⊆ Kᶜ → f z = avg f z r

variable {K : Set E} {f : E → ℝ} (h : Profile K f)
include h

omit [Nontrivial E] in
theorem Profile.integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → E} (hg : Measurable g) :
    Integrable (fun x ↦ f (g x)) μ := by
  obtain ⟨M,hm⟩ := h.bdd
  refine (integrable_const M).mono' (h.meas.comp hg).aestronglyMeasurable ?_
  exact ae_of_all _ fun x ↦ by
    change ‖f (g x)‖ ≤ M
    rw [Real.norm_of_nonneg (h.nonneg _)]
    exact hm _

omit [Nontrivial E] in
theorem Profile.ball_int (z : E) (r : ℝ) : IntegrableOn f (ball z r) := by
  let : IsFiniteMeasure (volume.restrict (ball z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact h.integrable measurable_id

theorem Profile.angle_int (z : E) (r : ℝ) :
    Integrable (fun u : Surface E ↦ f (z+r • u.val)) (angle E) :=
  h.integrable (measurable_const.add (measurable_const.smul measurable_subtype_coe))

theorem Profile.sub_ball {z : E} {r : ℝ} (hz : closedBall z r ⊆ closedBall (0:E) 2) :
    volume.real (ball z r) * f z ≤ ∫ x in ball z r, f x :=
  ball_submean (h.ball_int z r) (fun s _ _ ↦ h.angle_int z s)
    (fun s hs hs' ↦ h.sub z s hs ((closedBall_subset_closedBall hs').trans hz))

theorem Profile.mean_ball {z : E} {r : ℝ} (hz : closedBall z r ⊆ closedBall (0:E) 2)
    (he : closedBall z r ⊆ Kᶜ) : volume.real (ball z r) * f z = ∫ x in ball z r, f x :=
  ball_mean (h.ball_int z r) (fun s _ _ ↦ h.angle_int z s)
    (fun s hs hs' ↦ h.mean z s hs ((closedBall_subset_closedBall hs').trans hz)
      ((closedBall_subset_closedBall hs').trans he))

theorem Profile.compare {z y : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hy : closedBall y s ⊆ closedBall (0:E) 2) (he : closedBall y s ⊆ Kᶜ)
    (hd : dist z y + r ≤ s) :
    r^(Module.finrank ℝ E) * f z ≤ s^(Module.finrank ℝ E) * f y := by
  have hb : closedBall z r ⊆ closedBall y s := by
    intro x hx
    exact (dist_triangle x z y).trans (by linarith only [hd,mem_closedBall.mp hx])
  have ha : ball z r ⊆ ball y s := by
    intro x hx
    exact lt_of_le_of_lt (dist_triangle x z y) (by linarith only [hd,mem_ball.mp hx])
  have hh := (h.sub_ball (hb.trans hy)).trans ((setIntegral_mono_set (h.ball_int y s)
    (ae_of_all _ h.nonneg) (ae_of_all _ ha)).trans_eq (h.mean_ball hy he).symm)
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume y,
    Measure.addHaar_real_closedBall volume z hr.le,Measure.addHaar_real_closedBall volume y hs.le,
    mul_right_comm (r ^ _),mul_right_comm (s ^ _)] at hh
  exact le_of_mul_le_mul_right hh
    (ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)

omit [Nontrivial E] in
theorem Profile.mul {c : ℝ} (hc : 0 ≤ c) : Profile K (fun z ↦ c*f z) := by
  obtain ⟨M,hM⟩ := h.bdd
  refine ⟨measurable_const.mul h.meas,fun z ↦ mul_nonneg hc (h.nonneg z),?_,
    ⟨c*M,fun x ↦ mul_le_mul_of_nonneg_left (hM x) hc⟩,?_,?_⟩
  · intro x hx
    rw [h.zero x hx,mul_zero]
  · intro z r hr hz
    rw [avg,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.sub z r hr hz) hc
  intro z r hr hz he
  rw [avg,integral_const_mul]
  exact congrArg (c*·) (h.mean z r hr hz he)

omit [Nontrivial E] in
theorem Profile.shrink (hk : Pointed K) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Profile K (fun z ↦ f (a • z)) := by
  obtain ⟨M,hM⟩ := h.bdd
  have he (z : E) (r : ℝ) {y : E} (hy : y ∈ closedBall (a • z) (a*r)) :
      a⁻¹ • y ∈ closedBall z r := by
    rw [mem_closedBall,dist_eq_norm,show a⁻¹ • y - z = a⁻¹ • (y-a • z) by
      rw [smul_sub,inv_smul_smul₀ ha.ne'],norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ha,← dist_eq_norm]
    exact hy
  have hb (z : E) (r : ℝ) (hz : closedBall z r ⊆ closedBall (0:E) 2) :
      closedBall (a • z) (a*r) ⊆ closedBall (0:E) 2 := by
    intro y hy
    have hu := hz (he z r hy)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ha] at hu
    rw [mem_closedBall,dist_zero_right]
    linarith only [hu,ha']
  have huv (z : E) (r : ℝ) : avg (fun y ↦ f (a • y)) z r = avg f (a • z) (a*r) := by
    simp only [avg,smul_add,smul_smul]
  refine ⟨h.meas.comp (measurable_const.smul measurable_id),fun _ ↦ h.nonneg _,
    fun z hz ↦ h.zero _ (hk.smul a ha.le z hz),⟨M,fun _ ↦ hM _⟩,?_,?_⟩
  · intro z r hr hz
    rw [huv]
    exact h.sub _ _ (mul_pos ha hr) (hb z r hz)
  intro z r hr hz hy
  rw [huv]
  exact h.mean _ _ (mul_pos ha hr) (hb z r hz) fun y hy' hh ↦
    hy (he z r hy') (hk.smul _ (by positivity) _ hh)

#print axioms Profile.compare
#print axioms Profile.shrink
end
end KiwiLean.P5e.Cone.Caps

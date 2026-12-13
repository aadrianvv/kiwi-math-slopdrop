import KiwiLean.P5e.MeshMonitor
import KiwiLean.P5e.WienerMesh

/-! A capped directional exponential test for the normalized path pieces.
Only a positive exponential rate is needed in the lineage count. -/
namespace KiwiLean.P5e.Directional
open Real MeasureTheory ProbabilityTheory Filter
noncomputable section

structure Direction where
  proj : Plane → ℝ
  add : ∀ x y, proj (x+y) = proj x + proj y
  origin : proj 0 = 0
  cont : Continuous proj
  law : ∀ h, (planar h).map proj = normal h

def badge (D : Direction) (t L : ℝ) (x : Plane) := exp (t*D.proj x-L)
def signal (D : Direction) (t L : ℝ) (x : Plane) := min 1 (badge D t L x)
def raised (D : Direction) (t L : ℝ) (b : Bool) (x : Plane) :=
  if L < t*D.proj x then true else b

def cash (D : Direction) (t L : ℝ) (b : Bool) (x : Plane) :=
  if b then 1 else signal D t L x

variable (D : Direction) {t h : ℝ} (L : ℝ)

theorem signal_bounds (t : ℝ) (x : Plane) :
    0 ≤ signal D t L x ∧ signal D t L x ≤ 1 :=
  ⟨le_min zero_le_one (exp_pos _).le,min_le_left _ _⟩

theorem signal_high {x : Plane} (hx : L < t*D.proj x) : signal D t L x = 1 :=
  min_eq_left (one_le_exp_iff.mpr (sub_nonneg.mpr hx.le))

theorem mgf_le (hh : 0 < h) (hu : h ≤ 1) :
    decay h * exp (h/2) ≤ 1 := by
  rw [decay,inv_mul_le_iff₀ (by positivity),mul_one]
  rw [← neg_neg (h/2),exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(h/2))) (show 0 ≤ 1+h by positivity)
  nlinarith only [he,mul_le_of_le_one_right hh.le hu]

theorem signal_step (ht : t^2 = 1) (hh : 0 < h) (hu : h ≤ 1) (x : Plane) :
    decay h * (∫ y, signal D t L (x+y) ∂planar h) ≤ signal D t L x := by
  have hm : Measurable (fun y ↦ signal D t L (x+y)) := by
    have := D.cont
    unfold signal badge
    fun_prop
  have hi : Integrable (fun y ↦ signal D t L (x+y)) (planar h) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    exact (Real.norm_of_nonneg (signal_bounds D L t _).1).le.trans (signal_bounds D L t _).2
  refine le_min ?_ ?_
  · have hb := integral_mono hi (integrable_const 1) (fun y ↦ (signal_bounds D L t (x+y)).2)
    exact (mul_le_mul_of_nonneg_left hb (decay_pos hh).le).trans (by simpa using decay_le hh)
  have he (y : Plane) : badge D t L (x+y) = badge D t L x * exp (t*D.proj y) := by
    unfold badge
    rw [D.add,← exp_add]
    congr 1
    ring
  have hw : Integrable (fun y ↦ exp (t*y)) ((planar h).map D.proj) := by
    rw [D.law,normal]
    exact integrable_exp_mul_gaussianReal _
  have hx : Integrable (fun y ↦ badge D t L x * exp (t*D.proj y)) (planar h) :=
    (hw.comp_measurable D.cont.measurable).const_mul _
  have hj : (∫ y, exp (t*D.proj y) ∂planar h) = exp (h/2) := by
    rw [← integral_map D.cont.measurable.aemeasurable hw.aestronglyMeasurable,D.law,normal]
    change mgf (fun x ↦ x) (gaussianReal 0 h.toNNReal) t = _
    rw [mgf_fun_id_gaussianReal,Real.coe_toNNReal _ hh.le]
    simp [ht]
  have hb := integral_mono hi hx (fun y ↦ (min_le_right 1 _).trans_eq (he y))
  rw [integral_const_mul,hj] at hb
  refine (mul_le_mul_of_nonneg_left hb (decay_pos hh).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (exp_pos _).le (mgf_le hh hu)

def monitor (ht : t^2 = 1) (hh : 0 < h) (hu : h ≤ 1) : Monitor Bool h where
  start := false
  feed := raised D t L
  test := cash D t L
  B := 1
  feed_meas := by
    refine measurable_from_prod_countable_right fun b ↦ ?_
    have he : MeasurableSet {x : Plane | L < t*D.proj x} :=
      measurableSet_lt measurable_const (measurable_const.mul D.cont.measurable)
    exact Measurable.ite he (show Measurable (fun _ : Plane ↦ true) from measurable_const)
      (show Measurable (fun _ : Plane ↦ b) from measurable_const)
  test_meas := by
    refine measurable_from_prod_countable_right fun b ↦ ?_
    cases b
    · change Measurable (signal D t L)
      have := D.cont
      unfold signal badge
      fun_prop
    · exact measurable_const
  bounds := by
    intro b x
    cases b
    · exact signal_bounds D L t x
    · exact ⟨zero_le_one,le_rfl⟩
  move := by
    intro b x
    cases b
    · by_cases hx : L < t*D.proj x
      · change decay h * (∫ y, cash D t L (raised D t L false x) (x+y) ∂planar h)
          ≤ signal D t L x
        rw [raised,ite_eq_left hx,signal_high D L hx]
        simpa [cash] using decay_le hh
      · rw [raised,ite_eq_right hx]
        exact signal_step D L ht hh hu x
    · simpa [raised,cash] using decay_le hh

def High (D : Direction) (t L : ℝ) (X : ℝ → Plane) :=
  ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ L < t*D.proj (X u)

theorem flagged (ht : t^2 = 1) (hh : 0 < h) (hu : h ≤ 1)
    (X : Trajectory) (N : ℕ) (hs : ∃ i ≤ N, L < t*D.proj (X i)) :
    (monitor D L ht hh hu).run X (N+1) = true := by
  obtain ⟨i,hi,he⟩ := hs
  induction N,hi using Nat.le_induction with
  | base => exact ite_eq_left he
  | succ n _ ih =>
    rw [Monitor.run,ih]
    simp [monitor,raised]

theorem high_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ) (ht : t^2 = 1) :
    μ.real {ω | High D t L (X ω)} ≤ exp 1 * exp (-L) := by
  let S (N : ℕ) := {w : Trajectory | ∃ i ≤ N, L < t*D.proj (w i)}
  refine eventual_bound (U := fun N ↦ (sample N ∘ X) ⁻¹' S N) ?_ ?_
  · rintro ω ⟨u,hl,hr,hx⟩
    have hc : Continuous (fun u ↦ t*D.proj (X ω u)) :=
      continuous_const.mul (D.cont.comp (H.continuous ω))
    filter_upwards [((hc.tendsto _).comp (limit_index hl)).eventually
      (lt_mem_nhds hx)] with N hN
    exact ⟨_,index_le hr N,hN⟩
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hh := inv_pos.mpr hp
  have hu : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  refine (monitor D L ht hh hu).bound (H.mesh N hn) hh (mul_inv_cancel₀ hp.ne') ?_
    (T := {true}) (measurableSet_singleton _) (fun x hx ↦ flagged D L ht hh hu x N hx) ?_
  · filter_upwards [H.start] with ω hw
    change signal D t L (X ω (((0:ℕ):ℝ)/N)) ≤ _
    simp [signal,badge,hw,D.origin]
  · intro b x hb
    change raised D t L b x = true at hb
    rw [raised] at hb
    split at hb
    next hx =>
      cases b
      · exact (signal_high D L hx).ge
      · exact le_rfl
    · subst b; exact le_rfl

#print axioms high_bound
end
end KiwiLean.P5e.Directional
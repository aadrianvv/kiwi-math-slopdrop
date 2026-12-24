import KiwiLean.P5e.LagGauge
import KiwiLean.P5e.MeshMonitor

/-! Register for spaced hits of the same disk. The first coordinate counts
hits; the second is the number of grid steps still to wait. -/
namespace KiwiLean.P5e.Cooldown
open Real MeasureTheory
noncomputable section

abbrev State := ℕ × ℕ
def score (a : ℝ) := 1-drop/budget a

def trigger (a : ℝ) (M : ℕ) (c : Plane) (z : State) (x : Plane) : State :=
  if z.2 = 0 ∧ radial (x-c) ≤ a then (z.1+1,M) else z

def tick (N : ℕ) (z : State) : State := (z.1,min z.2 N - 1)

def pot (N k : ℕ) (a h : ℝ) (c : Plane) (z : State) (x : Plane) :=
  score a ^ (k-z.1) * lag N (min z.2 N) a h (radial (x-c))

theorem pot_meas (N k : ℕ) (a h : ℝ) (c : Plane) :
    Measurable (Function.uncurry (pot N k a h c)) := by
  refine measurable_from_prod_countable_right fun z ↦ ?_
  change Measurable (fun x ↦ pot N k a h c z x)
  unfold pot lag price heat radial
  fun_prop

theorem tick_meas (N : ℕ) (a : ℝ) (M : ℕ) (c : Plane) :
    Measurable (fun w : State × Plane ↦ tick N (trigger a M c w.1 w.2)) := by
  refine measurable_from_prod_countable_right fun z ↦ ?_
  have hm : Measurable (fun x : Plane ↦ radial (x-c)) := by unfold radial; fun_prop
  have he : MeasurableSet {x : Plane | z.2 = 0 ∧ radial (x-c) ≤ a} := by
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter (measurableSet_le hm measurable_const)
  have ht : Measurable (fun x ↦ trigger a M c z x) :=
    Measurable.ite he (show Measurable (fun _ : Plane ↦ (z.1+1,M)) from measurable_const)
      (show Measurable (fun _ : Plane ↦ z) from measurable_const)
  exact (measurable_of_countable (tick N)).comp ht

variable {a h : ℝ} {M N : ℕ} (H : Mesh a h N)
include H

theorem budget_pos : 0 < budget a :=
  (price_pos H.radius H.pos N 0).trans_le (price_cap H.pos H.fine H.total 0 le_rfl)

theorem score_bounds : 0 ≤ score a ∧ score a ≤ 1 :=
  ⟨H.q_pos.le.trans H.q_loss,sub_le_self _ (div_nonneg drop_pos.le (budget_pos H).le)⟩

theorem pot_bounds (k : ℕ) (c : Plane) (z : State) (x : Plane) :
    0 ≤ pot N k a h c z x ∧ pot N k a h c z x ≤ budget a := by
  have ht := H.lag_bounds (min_le_right z.2 N) (radial_nonneg (x-c))
  have hs := score_bounds H
  exact ⟨mul_nonneg (pow_nonneg hs.1 _) (zero_le_one.trans ht.1),
    (mul_le_of_le_one_left (zero_le_one.trans ht.1) (pow_le_one₀ hs.1 hs.2)).trans ht.2⟩

theorem pot_done (k : ℕ) (c : Plane) (z : State) (x : Plane) (hz : k ≤ z.1) :
    1 ≤ pot N k a h c z x := by
  rw [pot,Nat.sub_eq_zero_of_le hz,pow_zero,one_mul]
  exact (H.lag_bounds (min_le_right _ _) (radial_nonneg _)).1

theorem tick_step (k : ℕ) (c : Plane) (z : State) (x : Plane) :
    decay h * (∫ y, pot N k a h c (tick N z) (x+y) ∂planar h) ≤
      pot N k a h c z x := by
  have ht : min (tick N z).2 N = min z.2 N - 1 :=
    min_eq_left ((Nat.sub_le _ _).trans (min_le_right _ _))
  have he (y : Plane) : x+y-c = (x-c)+y := by abel
  simp only [pot,ht,he,show (tick N z).1 = z.1 from rfl,integral_const_mul]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (score_bounds H).1 _)
  cases min z.2 N with
  | zero => simp only [Nat.zero_sub,lag_zero]; exact price_average H (x-c)
  | succ l => exact H.lag_step l (x-c)

variable (hm : (M:ℝ)*h = a)
include hm

theorem steps_le : M ≤ N := by
  exact_mod_cast (le_of_mul_le_mul_right (show (M:ℝ)*h ≤ (N:ℝ)*h by
    rw [hm,H.total]; exact H.size) H.pos)

theorem trigger_price (k : ℕ) (c : Plane) (z : State) (x : Plane) :
    pot N k a h c (trigger a M c z x) x ≤ pot N k a h c z x := by
  unfold trigger
  split
  next hz =>
    have hh := H.lag_start hm (radial_nonneg _) hz.2
    have hu := steps_le H hm
    simp only [pot,hz.1,min_eq_left hu,Nat.zero_min,lag_zero]
    have hs := score_bounds H
    rcases le_or_gt k z.1 with h₁ | h₁
    · rw [Nat.sub_eq_zero_of_le h₁,Nat.sub_eq_zero_of_le (by omega : k ≤ z.1+1),
        pow_zero,one_mul,one_mul]
      exact hh.trans (mul_le_of_le_one_left (price_pos H.radius H.pos _ _).le hs.2)
    rw [show k-z.1 = k-(z.1+1)+1 by omega,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (pow_nonneg hs.1 _)
  · exact le_rfl

def machine (H : Mesh a h N) (hm : (M:ℝ)*h = a) (k : ℕ) (c : Plane) :
    Monitor State h where
  start := (0,0)
  feed z x := tick N (trigger a M c z x)
  test := pot N k a h c
  B := budget a
  feed_meas := tick_meas _ _ _ _
  test_meas := pot_meas _ _ _ _ _
  bounds := pot_bounds H k c
  move z x := (tick_step H k c _ x).trans (trigger_price H hm k c z x)

theorem count_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Trajectory} (G : GaussianMesh h N X μ)
    (k : ℕ) (c : Plane) (S : Set Trajectory)
    (hs : ∀ x ∈ S, k ≤ ((machine H hm k c).run x (N+1)).1) :
    μ.real (X ⁻¹' S) ≤ exp 1 * (score a ^ k * budget a) := by
  refine (machine H hm k c).bound G H.pos H.total ?_
    (T := {z | k ≤ z.1}) (Set.to_countable _).measurableSet hs ?_
  · refine ae_of_all _ fun ω ↦ ?_
    change pot N k a h c (0,0) (X ω 0) ≤ _
    simp only [pot,Nat.sub_zero,Nat.zero_min,lag_zero]
    exact mul_le_mul_of_nonneg_left (price_cap H.pos H.fine H.total _ (radial_nonneg _))
      (pow_nonneg (score_bounds H).1 _)
  · intro z x hz
    exact (pot_done H k c (trigger a M c z x) x hz).trans (trigger_price H hm k c z x)

#print axioms count_tail
end
end KiwiLean.P5e.Cooldown
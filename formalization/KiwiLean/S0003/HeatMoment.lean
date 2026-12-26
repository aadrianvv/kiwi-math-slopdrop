import KiwiLean.S0003.HeatPotential

/-! A Gaussian upper bound and an upper volume-growth bound imply
the required diffusive second moment. Sum on annuli at integer
multiples of the diffusive scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped Function
namespace Rayleigh

def momentCoeff (d : ℕ) (A B b : ℝ) :=
  A * B * ∑' n : ℕ, ((n:ℝ)+1)^(d+2) * exp (-b*n)

lemma moment_sum (d : ℕ) {b : ℝ} (bp : 0 < b) :
    Summable fun n : ℕ => ((n:ℝ)+1)^(d+2) * exp (-b*n) := by
  have H := ((summable_nat_add_iff 1).2 (summable_pow_mul_exp_neg_nat_mul (d+2) bp)).mul_right
    (exp b)
  convert H using 1
  ext n
  push_cast
  rw [mul_assoc,← exp_add]
  ring_nf

lemma moment_nonneg (d : ℕ) {A B b : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B) :
    0 ≤ momentCoeff d A B b := by
  unfold momentCoeff
  exact mul_nonneg (mul_nonneg an bn) (tsum_nonneg fun _ => by positivity)

def heatEnvelope (d : ℕ) (A b t x : ℝ) :=
  A / (√t)^d * exp (-b*(x/√t)^2)

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] (ν : Measure M) [IsFiniteMeasure ν]
  (x : M) {A B b t : ℝ} {d : ℕ}

def annulus (x : M) (t : ℝ) (n : ℕ) :=
  {y | dist y x / √t ∈ Ico (n:ℝ) (n+1)}

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
lemma annulus_upper (tp : 0 < t) (an : 0 ≤ A) (bn : 0 ≤ b)
    {k : M → ℝ} (upper : ∀ y, k y ≤ heatEnvelope d A b t (dist y x)) (n : ℕ)
    (y : M) (hy : y ∈ annulus x t n) :
    dist y x ^ 2 * k y ≤ (((n:ℝ)+1)*√t)^2 * (A / (√t)^d * exp (-b*n)) := by
  apply (mul_le_mul_of_nonneg_left (upper y) (sq_nonneg _)).trans
  refine mul_le_mul (pow_le_pow_left₀ dist_nonneg
    ((div_lt_iff₀ (sqrt_pos.2 tp)).mp hy.2).le _) ?_ ?_ (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_monotone
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr bn)
    have h : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    exact h.trans (pow_le_pow_left₀ (by positivity) hy.1 _)
  unfold heatEnvelope
  positivity

theorem heat_moment (tp : 0 < t) (an : 0 ≤ A) (B0 : 0 ≤ B) (bp : 0 < b)
    (volumeBound : ∀ s : ℝ, 0 < s → ν.real (Metric.ball x s) ≤ B*s^d)
    {k : M → ℝ} (upper : ∀ y, k y ≤ heatEnvelope d A b t (dist y x)) :
    ∫ y, dist y x^2 * k y ∂ν ≤ momentCoeff d A B b * t := by
  let f := fun y => dist y x^2 * k y
  by_cases I : Integrable f ν
  case neg =>
    rw [integral_undef I]
    exact mul_nonneg (moment_nonneg d an B0) tp.le
  let S := annulus x t
  have C : (⋃ n : ℕ, S n) = univ := by
    refine eq_univ_iff_forall.mpr fun y => mem_iUnion.mpr ⟨⌊dist y x / √t⌋₊,?_⟩
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have m (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_Ico.preimage ((continuous_id.dist continuous_const).div_const _).measurable
  have D : Pairwise (Disjoint on S) := by
    intro n p np
    exact Set.disjoint_left.mpr fun y ny py =>
      np ((Nat.floor_eq_on_Ico _ _ ny).symm.trans (Nat.floor_eq_on_Ico _ _ py))
  have J := hasSum_integral_iUnion m D (show IntegrableOn f (⋃ n, S n) ν from I.integrableOn)
  rw [C,setIntegral_univ] at J
  have T := ((moment_sum d bp).hasSum.mul_left (A*B)).mul_right t
  refine hasSum_le (fun n => ?_) J T
  let s := ((n:ℝ)+1)*√t
  have sp : 0 < s := by unfold s; positivity
  have inc : S n ⊆ Metric.ball x s := fun _ h => (div_lt_iff₀ (sqrt_pos.2 tp)).mp h.2
  have v := (measureReal_mono inc).trans (volumeBound s sp)
  have L := setIntegral_mono_on (s := S n) (μ := ν) I.integrableOn (integrable_const _)
    (m n) (annulus_upper x tp an bp.le upper n)
  rw [setIntegral_const,smul_eq_mul] at L
  refine L.trans ((mul_le_mul_of_nonneg_right v (by positivity)).trans (le_of_eq ?_))
  unfold s
  rw [mul_pow,mul_pow,sq_sqrt tp.le,pow_add]
  have z := sqrt_pos.2 tp
  field_simp

end Rayleigh
end KiwiLean.S0003

import KiwiLean.P4b.FBMQuarterLaw
import KiwiLean.P4b.QuarterContacts
import KiwiLean.P4b.GaussianIncrements

/-! Scale-correct endpoint moments and a single compact path moment
suffice for all local tangent-area tests. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real Quarter
open scoped unitInterval
noncomputable section

variable (F : FBM (1/2))

theorem local_guard (ω : F.Ω) {a M : ℝ} (hm : 0 ≤ M) (f : C(I, ℝ))
    (hf : ∀ z : I, f z = F.B (a+3*(z:ℝ)) ω - F.B a ω) (hn : ‖f‖ ≤ M/3) :
    localOK (fun t ↦ F.B t ω) (F.area ω) a M := by
  have hb (u : ℝ) (hu : u ∈ Icc a (a+3)) : ‖F.B u ω - F.B a ω‖ ≤ M/3 := by
    let z : I := ⟨(u-a)/3,by constructor <;> linarith [hu.1,hu.2]⟩
    have hz : a+3*(z:ℝ) = u := by dsimp [z]; ring
    have he := hf z
    rw [hz] at he
    rw [← he]
    exact (f.norm_coe_le_norm z).trans hn
  constructor
  · rw [← Real.norm_eq_abs]
    exact (hb _ ⟨by linarith,le_rfl⟩).trans (by linarith)
  intro x hx y hy
  have he : F.area ω x - F.area ω y - (x-y)*F.B a ω =
      ∫ u in y..x, F.B u ω - F.B a ω := by
    unfold area
    rw [intervalIntegral.integral_interval_sub_left
      ((F.paths ω).intervalIntegrable _ _) ((F.paths ω).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((F.paths ω).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul]
  rw [he,← Real.norm_eq_abs]
  have hl : |x-y| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M/3) ?_).trans ?_
  · intro u hu
    exact hb u ⟨(le_min hy.1 hx.1).trans hu.1.le,hu.2.trans (max_le hy.2 hx.2)⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl hm]

def localMoment (q : ℕ) := ∫ ω, (3:ℝ)^q * ‖F.block 3 ω‖^q ∂F.μ

theorem localMoment_nonneg (q : ℕ) : 0 ≤ F.localMoment q :=
  integral_nonneg fun _ ↦ by positivity

theorem block_tail (q : ℕ) {M : ℝ} (hm : 0 < M) :
    F.μ.real {ω | M/3 < ‖F.block 3 ω‖} ≤ F.localMoment q / M^q := by
  have hi : Integrable (fun ω ↦ ‖F.block 3 ω‖^q) F.μ :=
    ((F.block_law 3).memLp (p := q) (by simp)).integrable_norm_pow'
  have hn : ∀ᵐ ω ∂F.μ, 0 ≤ (3:ℝ)^q * ‖F.block 3 ω‖^q :=
    ae_of_all _ fun _ ↦ by positivity
  have h := mul_meas_ge_le_integral_of_nonneg hn (hi.const_mul ((3:ℝ)^q)) (M^q)
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) h
  intro ω hω
  change M/3 < ‖F.block 3 ω‖ at hω
  change M^q ≤ (3:ℝ)^q * ‖F.block 3 ω‖^q
  rw [← mul_pow]
  exact pow_le_pow_left₀ hm.le (by linarith) q

theorem endpoint_tail (q : ℕ) {N k : ℕ} (hN : 2 ≤ N) (hk : k ∈ sites N)
    {M : ℝ} (hm : 0 < M) :
    F.μ.real {ω | √N*M < |F.B k ω|} ≤ Dyadic.moment q * 2^q / M^q := by
  have hv : Var[F.B k; F.μ] ≤ (2*√N)^2 := by
    rw [variance_eq_integral (F.gaussian.aemeasurable _),F.centered]
    simp only [sub_zero,pow_two]
    rw [F.brownian_second (Nat.cast_nonneg _) le_rfl,← sq, mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [(mem_sites hk).2]
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he := Dyadic.normal_tail (F.gaussian.hasGaussianLaw_eval k) (F.centered k)
    (by positivity) hv q (show 0 < √N*M by positivity)
  rw [show (2*√N)/(√N*M) = 2/M by field_simp,div_pow,← mul_div_assoc] at he
  refine le_trans ?_ he
  refine measureReal_mono ?_
  intro ω hω
  change √N*M < |F.B k ω| at hω
  change √N*M ≤ |F.B k ω|
  exact hω.le

#print axioms local_guard
#print axioms block_tail
#print axioms endpoint_tail
end
end KiwiLean.P4b.FBM

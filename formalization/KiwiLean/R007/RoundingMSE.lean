import KiwiLean.R007.EarlyWingCoupling
import Mathlib.Probability.Moments.Variance
/-! An all-scale estimate for the actual paired initial endpoint.
The signed error in replacing a Boltzmann count with an exponential
is centered after taking the two independent wings, *without* a
Gaussian or conditioning hypothesis. All coordinates can share the
same exponential noise for every cutoff. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter Set

def roundingLoss (h x:ℝ) : ℝ := x-h*(rounded h x:ℝ)

@[fun_prop] theorem measurable_roundingLoss (h:ℝ) : Measurable (roundingLoss h) := by
  unfold roundingLoss;fun_prop

theorem roundingLoss_bounds {h x:ℝ} (hh:0<h) (hx:0≤x) :
    roundingLoss h x ∈ Icc 0 h := by
  have H := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le))
  have J := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
  change 0≤x-h*(⌊x/h⌋₊:ℝ) ∧ x-h*(⌊x/h⌋₊:ℝ)≤h
  constructor <;> nlinarith only [H,J]

def rowLoss {d:ℕ} (h w:Fin d→ℝ) (x:Fin d→ℝ) : ℝ := ∑i, w i*roundingLoss (h i) (x i)

private theorem loss_bounds (h w:ℝ) (hh:0<h) (hw:0≤w) :
    ∀ᵐx ∂unitExp, w*roundingLoss h x ∈ Icc 0 (w*h) :=
  unitExp_nonnegative.mono fun _ hx=>⟨mul_nonneg hw (roundingLoss_bounds hh hx).1,
    mul_le_mul_of_nonneg_left (roundingLoss_bounds hh hx).2 hw⟩

private theorem weightedLossLp (h w:ℝ) (hh:0<h) (hw:0≤w) :
    MemLp (fun x=>w*roundingLoss h x) 2 unitExp :=
  memLp_of_bounded (loss_bounds h w hh hw) (by fun_prop) 2

theorem rowLossLp {d:ℕ} (h w:Fin d→ℝ) (hh:∀i,0<h i) (hw:∀i,0≤w i) :
    MemLp (rowLoss h w) 2 (expNoise d) := by
  unfold rowLoss expNoise
  exact memLp_finsetSum univ fun i _=>(weightedLossLp _ _ (hh i) (hw i)).comp_measurePreserving
    (measurePreserving_eval _ i)

theorem rowLoss_variance {d:ℕ} (h w:Fin d→ℝ) (hh:∀i,0<h i) (hw:∀i,0≤w i) :
    variance (rowLoss h w) (expNoise d) ≤ ∑i,(w i*h i/2)^2 := by
  have A := variance_sum_pi (μ:=fun _:Fin d=>unitExp)
     (X:=fun i x=>w i*roundingLoss (h i) x) (fun i=>weightedLossLp _ _ (hh i) (hw i))
  have E : rowLoss h w=∑i:Fin d, fun x:Fin d→ℝ=>w i*roundingLoss (h i) (x i) := by
    funext x;simp [rowLoss]
  rw [E,expNoise,A]
  exact sum_le_sum fun i _=>by
    simpa using variance_le_sq_of_bounded (loss_bounds _ _ (hh i) (hw i)) (by fun_prop)

theorem paired_iid_square {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {f:Ω→ℝ} (hf:MemLp f 2 μ) :
    (∫z:Ω×Ω,(f z.1-f z.2)^2 ∂μ.prod μ) = 2*variance f μ := by
  have hz : (∫z:Ω×Ω,f z.1-f z.2 ∂μ.prod μ)=0 := by
    rw [integral_sub ((hf.integrable (by norm_num)).comp_fst μ) ((hf.integrable (by norm_num)).comp_snd μ),
      integral_fun_fst,integral_fun_snd,sub_self]
  have E := variance_add_prod hf hf.neg
  have A : variance (fun z:Ω×Ω=>f z.1-f z.2) (μ.prod μ) = variance f μ + variance f μ := by
    simpa only [sub_eq_add_neg,Pi.neg_apply,variance_neg] using E
  rw [variance_eq_integral (X:=fun z:Ω×Ω=>f z.1-f z.2) ((hf.comp_fst μ).aemeasurable.sub (hf.comp_snd μ).aemeasurable),hz] at A
  simpa only [sub_zero,two_mul] using A

/-- Integrated squared error of the signed pairing under its true iid
exponential coupling. Dimension does not enter except through the
sum of squared mesh-weight products. -/
theorem signed_rounding_mse {d:ℕ} (h w:Fin d→ℝ) (hh:∀i,0<h i) (hw:∀i,0≤w i) :
    (∫z:(Fin d→ℝ)×(Fin d→ℝ), (rowLoss h w z.1-rowLoss h w z.2)^2
      ∂(expNoise d).prod (expNoise d)) ≤ 2*∑i,(w i*h i/2)^2 := by
  rw [paired_iid_square (rowLossLp _ _ hh hw)]
  exact mul_le_mul_of_nonneg_left (rowLoss_variance _ _ hh hw) (by norm_num)

/-- A finite-mesh estimate for every simultaneously coupled graphical
test with w_k(i)=min(1,k/i). Squared error is ≤d*k²/(2*M²),
not O(d²/M) from summing absolute errors. In particular this goes
to zero for each fixed test whenever d=O(M). -/
theorem capped_rounding_mse (M:ℝ) (hM:0<M) (d k:ℕ) :
    let h:Fin d→ℝ:=fun i=>((i.val:ℝ)+1)/M
    let w:Fin d→ℝ:=fun i=>min 1 ((k:ℝ)/((i.val:ℝ)+1))
    (∫z:(Fin d→ℝ)×(Fin d→ℝ), (rowLoss h w z.1-rowLoss h w z.2)^2
      ∂(expNoise d).prod (expNoise d)) ≤ (d:ℝ)*(k:ℝ)^2/(2*M^2) := by
  dsimp only
  let h(i:Fin d):ℝ:=((i.val:ℝ)+1)/M
  let w(i:Fin d):ℝ:=min 1 ((k:ℝ)/((i.val:ℝ)+1))
  have hp(i:Fin d):0<h i:=by dsimp [h];positivity
  have wp(i:Fin d):0≤w i:=le_min (by norm_num) (by positivity)
  have B(i:Fin d):w i*h i ≤ (k:ℝ)/M := by
    calc
      _ ≤ ((k:ℝ)/((i.val:ℝ)+1))*h i := mul_le_mul_of_nonneg_right (min_le_right _ _) (hp i).le
      _ = _ := by dsimp [h];field_simp
  apply (signed_rounding_mse h w hp wp).trans
  calc
    _ ≤ 2*∑_i:Fin d,((k:ℝ)/M/2)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (B i) (by norm_num)) 2
    _ = _ := by simp;ring

#print axioms signed_rounding_mse
#print axioms capped_rounding_mse
end KiwiLean.R007.BlockFourier

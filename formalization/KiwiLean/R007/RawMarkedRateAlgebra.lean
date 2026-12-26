import KiwiLean.R007.MarkedPinLimit
import KiwiLean.R007.ShiftedRateLimit
/-! A rank-one matrix limit for the four real marked rare-event masses. The
positive-width denominators and the 2L removed from each window are both
retained. Convergence holds even when endpoint tests have zero probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology
theorem raw_marked_rate_algebra {z:Bool→Bool→ℝ→ℝ} {a:ℕ→ℝ→ℝ}
    {b:Bool→Bool→ℕ→ℝ→ℝ} {θ M:ℝ} {L p r:ℕ→ℝ}
    (zp:∀ i j n s,0≤b i j n s) (pp:∀n,0<p n) (rp:∀n,0≤r n)
    (r0:Tendsto r atTop (𝓝 0)) (A:∀n,∀ᶠ t:ℝ in atTop,exp (θ*t)*a n (t-2*L n)≤M)
    (lim:∀n,∃ f g:Bool→ℝ,∀i j,Tendsto (fun s=>exp (θ*s)*b i j n s) atTop (𝓝 (g j*f i)))
    (err:∀i j n,∀ᶠ t:ℝ in atTop,0≤z i j t-b i j n (t-2*L n)/p n ∧
      z i j t-b i j n (t-2*L n)/p n≤r n*a n (t-2*L n)):
    ∃ k:Bool→Bool→ℝ,(∀i j,Tendsto (fun t=>exp (θ*t)*z i j t) atTop (𝓝 (k i j)))∧
      k true true*k false false=k true false*k false true:=by
  choose f g H using lim
  let c:=fun i j n=>exp (θ*(2*L n))*(g n j*f n i)/p n
  let proxy:=fun i j n t=>exp (θ*t)*b i j n (t-2*L n)/p n
  have B(i j n):Tendsto (proxy i j n) atTop (𝓝 (c i j n)):=shifted_scaled_limit (H n i j) (L n) (p n)
  have nonneg(i j):0≤c i j 0:=ge_of_tendsto (B i j 0) (Eventually.of_forall fun t=>
    div_nonneg (mul_nonneg (exp_pos _).le (zp i j 0 (t-2*L 0))) (pp 0).le)
  have R:Tendsto (fun n=>r n*M) atTop (𝓝 0):=by simpa only [zero_mul] using r0.mul_const M
  refine marked_rank_one (Z:=fun i j t=>exp (θ*t)*z i j t) (B:=proxy) (b:=c)
    (r:=fun n=>r n*M) nonneg R B ?_ ?_
  · intro i j n
    filter_upwards [A n,err i j n] with t au Ht
    have ep:0≤exp (θ*t):=(exp_pos _).le
    have lower:=mul_le_mul_of_nonneg_left (sub_nonneg.mp Ht.1) ep
    have upper:=mul_le_mul_of_nonneg_left Ht.2 ep
    have cap:=mul_le_mul_of_nonneg_left au (rp n)
    simp only [proxy]
    rw [mul_div_assoc]
    constructor
    · exact lower
    · nlinarith only [upper,cap]
  · intro n;dsimp [c];ring
#print axioms raw_marked_rate_algebra
end KiwiLean.R007.Gaussian

import KiwiLean.R007.GaussianClockContrast
import Mathlib.MeasureTheory.Integral.Pi
/-! An entire weighted chunk of independent Laplace differences has
an EXACT Gaussian mixture. The mixing variable is a positive sum of
independent exponential clocks. Thus coupling its total to a normal
requires neither Berry--Esseen nor a stopping time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter

def chunkClock {d:ℕ} (a:Fin d→ℝ) (x:Fin d→ℝ):ℝ:=∑i,a i^2*x i
def clockChunk {d:ℕ} (a:Fin d→ℝ) (z:(Fin d→ℝ)×ℝ):ℝ:=Real.sqrt (2*chunkClock a z.1)*z.2
def lapChunk {d:ℕ} (a:Fin d→ℝ) (x:Fin d→ℝ×ℝ):ℝ:=∑i,a i*lap (x i)

@[fun_prop] theorem measurable_chunkClock {d:ℕ} (a:Fin d→ℝ):Measurable (chunkClock a):=by
  unfold chunkClock;fun_prop
@[fun_prop] theorem measurable_clockChunk {d:ℕ} (a:Fin d→ℝ):Measurable (clockChunk a):=by
  unfold clockChunk;fun_prop
@[fun_prop] theorem measurable_lapChunk {d:ℕ} (a:Fin d→ℝ):Measurable (lapChunk a):=by
  unfold lapChunk;fun_prop

theorem chunkClock_ae_nonneg {d:ℕ} (a:Fin d→ℝ):
    ∀ᵐx ∂expNoise d,0≤chunkClock a x:=by
  have H(i:Fin d):∀ᵐx ∂expNoise d,0≤x i:=
    (measurePreserving_eval (fun _:Fin d=>unitExp) i).quasiMeasurePreserving.ae unitExp_nonnegative
  filter_upwards [ae_all_iff.mpr H] with x hx
  exact sum_nonneg fun i _=>mul_nonneg (sq_nonneg _) (hx i)

theorem weighted_lap_chunk_char {d:ℕ} (a:Fin d→ℝ) (t:ℝ):
    charFun ((Measure.pi (fun _:Fin d=>unitExp.prod unitExp)).map (lapChunk a)) t =
      ∏i,(1+(((t*a i:ℝ):ℂ))^2)⁻¹ := by
  rw [charFun_apply_real,integral_map (measurable_lapChunk a).aemeasurable (by fun_prop)]
  have termIdentity (x:Fin d→ℝ×ℝ):Complex.exp ((t:ℂ)*(lapChunk a x:ℂ)*Complex.I)=
      ∏i,phase (t*a i*lap (x i)) := by
    unfold lapChunk phase;push_cast;rw [mul_sum,sum_mul,Complex.exp_sum]
    congr 1;ext i;ring
  simp_rw [termIdentity]
  rw [integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>unitExp.prod unitExp)
    (fun i z=>phase (t*a i*lap z))]
  apply prod_congr rfl;intro i _
  have P:=paired_exp_char (t*a i)
  rw [charFun_apply_real,integral_map measurable_lap.aemeasurable (by fun_prop)] at P
  simpa only [phase,Complex.ofReal_mul,mul_assoc] using P

theorem weighted_clock_chunk_char {d:ℕ} (a:Fin d→ℝ) (t:ℝ):
    charFun (((expNoise d).prod (gaussianReal 0 1)).map (clockChunk a)) t =
      ∏i,(1+(((t*a i:ℝ):ℂ))^2)⁻¹ := by
  rw [charFun_apply_real,integral_map (measurable_clockChunk a).aemeasurable (by fun_prop)]
  let F(z:(Fin d→ℝ)×ℝ):=phase (t*clockChunk a z)
  have HE:(fun z:(Fin d→ℝ)×ℝ=>Complex.exp ((t:ℂ)*(clockChunk a z:ℂ)*Complex.I))=F:=by
    funext z;simp [F,phase]
  have HI:Integrable F ((expNoise d).prod (gaussianReal 0 1)):=
    (integrable_const (1:ℝ)).mono' (by dsimp [F,phase];fun_prop)
      (ae_of_all _ fun z=>by dsimp [F];simp)
  rw [HE,integral_prod F HI]
  calc
    _ = ∫x:Fin d→ℝ,Complex.exp (-((t:ℂ)^2)*(chunkClock a x:ℂ)) ∂expNoise d :=
      integral_congr_ae ((chunkClock_ae_nonneg a).mono fun x hx=>clock_fiber (chunkClock a x) t hx)
    _ = ∫x:Fin d→ℝ,∏i,Complex.exp (-(((t*a i:ℝ):ℂ)^2)*(x i:ℂ)) ∂expNoise d := by
      apply integral_congr_ae;apply ae_of_all;intro x
      unfold chunkClock;push_cast;rw [mul_sum,Complex.exp_sum]
      apply prod_congr rfl;intro i _;congr 1;ring
    _ = _ := by
      rw [expNoise,integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>unitExp)
        (fun i (x:ℝ)=>Complex.exp (-(((t*a i:ℝ):ℂ)^2)*(x:ℂ)))]
      apply prod_congr rfl;intro i _
      have ha:(-(((t*a i:ℝ):ℂ)^2)).re<1:=by
        rw [←Complex.ofReal_pow,←Complex.ofReal_neg,Complex.ofReal_re];nlinarith [sq_nonneg (t*a i)]
      rw [unitExp_transform _ ha];simp

theorem exact_weighted_chunk_law {d:ℕ} (a:Fin d→ℝ):
    ((expNoise d).prod (gaussianReal 0 1)).map (clockChunk a) =
      (Measure.pi (fun _:Fin d=>unitExp.prod unitExp)).map (lapChunk a) := by
  apply Measure.ext_of_charFun
  funext t;rw [weighted_lap_chunk_char,weighted_clock_chunk_char]

#print axioms exact_weighted_chunk_law
end KiwiLean.R007.BlockFourier


import KiwiLean.R007.ChunkClockLaw
/-! An actual mean-square transport of one weighted Laplace chunk onto
its normal counterpart. The unstandardized squared error is bounded
by 2 Σa⁴/Σa² (≤2 for unit weights), regardless of chunk length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter

def clockMass {d:ℕ} (a:Fin d→ℝ):ℝ:=∑i,a i^2
def normalChunk {d:ℕ} (a:Fin d→ℝ) (z:(Fin d→ℝ)×ℝ):ℝ:=Real.sqrt (2*clockMass a)*z.2

theorem chunkClockLp {d:ℕ} (a:Fin d→ℝ):MemLp (chunkClock a) 2 (expNoise d):=by
  unfold chunkClock expNoise
  exact memLp_finsetSum univ fun i _=>(unitExp_L2.const_mul (a i^2)).comp_measurePreserving (measurePreserving_eval _ i)

theorem chunkClock_mean {d:ℕ} (a:Fin d→ℝ):
    (∫x,chunkClock a x ∂expNoise d)=clockMass a := by
  let V(i:Fin d) (x:Fin d→ℝ):=a i^2*x i
  have E(i:Fin d):MemLp (V i) 2 (expNoise d):=(unitExp_L2.const_mul _).comp_measurePreserving (measurePreserving_eval (fun _:Fin d=>unitExp) i)
  unfold chunkClock clockMass
  rw [integral_finsetSum _ (fun i _=>(E i).integrable (by norm_num))]
  apply sum_congr rfl;intro i _
  have P:=measurePreserving_eval (fun _:Fin d=>unitExp) i
  have H := unitExp_pow_moment 1
  simp at H
  have C:(∫x:Fin d→ℝ,x i ∂expNoise d)=(∫x:ℝ,x ∂unitExp):=by
    change (∫x:Fin d→ℝ,id (Function.eval i x) ∂Measure.pi (fun _:Fin d=>unitExp))=_
    rw [←integral_map P.measurable.aemeasurable (show AEStronglyMeasurable id _ by fun_prop),P.map_eq]
    rfl
  rw [integral_const_mul,C,H,mul_one]

theorem chunkClock_energy {d:ℕ} (a:Fin d→ℝ) :
    (∫x,(chunkClock a x-clockMass a)^2 ∂expNoise d)=∑i,a i^4 := by
  have E:chunkClock a = ∑i:Fin d,fun x:Fin d→ℝ=>a i^2*x i := by
    funext x;simp [chunkClock]
  have A:=variance_sum_pi (μ:=fun _:Fin d=>unitExp) (X:=fun i x=>a i^2*x) (fun i=>unitExp_L2.const_mul _)
  rw [←chunkClock_mean,←variance_eq_integral (measurable_chunkClock a).aemeasurable,E,expNoise,A]
  apply sum_congr rfl;intro i _
  rw [variance_const_mul,unitExp_variance];ring

theorem sqrt_clock_distance {s m:ℝ} (hs:0≤s) (hm:0<m) :
    (Real.sqrt (2*s)-Real.sqrt (2*m))^2≤2*(s-m)^2/m := by
  let a:=Real.sqrt (2*s)
  let b:=Real.sqrt (2*m)
  have A:a^2=2*s:=Real.sq_sqrt (by positivity)
  have B:b^2=2*m:=Real.sq_sqrt (by positivity)
  have P:(a-b)*(a+b)=2*(s-m):=by nlinarith only [A,B]
  have C:b^2≤(a+b)^2:=by dsimp [a,b];nlinarith [mul_nonneg (Real.sqrt_nonneg (2*s)) (Real.sqrt_nonneg (2*m)),sq_nonneg (Real.sqrt (2*s))]
  have Z:=mul_le_mul_of_nonneg_left C (sq_nonneg (a-b))
  rw [←mul_pow (a-b) (a+b),P,B] at Z
  apply (le_div_iff₀ hm).mpr
  change (a-b)^2*m≤_
  nlinarith only [Z]

theorem clock_chunk_mean_square {d:ℕ} (a:Fin d→ℝ) (h:0<clockMass a):
    (∫z,(clockChunk a z-normalChunk a z)^2 ∂(expNoise d).prod (gaussianReal 0 1)) ≤
      2*(∑i,a i^4)/clockMass a := by
  let cost (x:Fin d→ℝ):=(Real.sqrt (2*chunkClock a x)-Real.sqrt (2*clockMass a))^2
  have E:(fun z:(Fin d→ℝ)×ℝ=>(clockChunk a z-normalChunk a z)^2)=fun z=>cost z.1*z.2^2:=by
    funext z;unfold clockChunk normalChunk cost;ring
  have G:(∫g:ℝ,g^2 ∂gaussianReal 0 1)=1:=by
    have H:=variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at H
    simpa using H
  rw [E,integral_prod_mul cost (fun g:ℝ=>g^2),G,mul_one]
  have I:Integrable (fun x=>(chunkClock a x-clockMass a)^2) (expNoise d):=
    ((chunkClockLp a).sub (memLp_const _)).integrable_sq
  calc
    _ ≤ ∫x,(2/clockMass a)*(chunkClock a x-clockMass a)^2 ∂expNoise d := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x=>sq_nonneg _) (I.const_mul _)
      filter_upwards [chunkClock_ae_nonneg a] with x hx
      exact (sqrt_clock_distance hx h).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul,chunkClock_energy];ring

theorem normalChunk_law {d:ℕ} (a:Fin d→ℝ):
    ((expNoise d).prod (gaussianReal 0 1)).map (normalChunk a) =
      (gaussianReal 0 1).map (fun g:ℝ=>Real.sqrt (2*clockMass a)*g) := by
  rw [show normalChunk a=(fun g:ℝ=>Real.sqrt (2*clockMass a)*g)∘Prod.snd from rfl,
    ←Measure.map_map (by fun_prop) measurable_snd,Measure.map_snd_prod]
  simp

#print axioms clock_chunk_mean_square
#print axioms normalChunk_law
end KiwiLean.R007.BlockFourier

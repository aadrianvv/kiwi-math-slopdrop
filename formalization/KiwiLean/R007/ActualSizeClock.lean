import KiwiLean.R007.PhysicalClockLimit
import KiwiLean.R007.PhysicalSideSlope
/-! For real Boltzmann q the exact standard deviation used in lattice
inversion, at a contiguous side d=2N, divides by M*sqrt M to the
nonzero physical continuum standard deviation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real Set
open scoped Topology Interval

def originalWingSd (M:ℝ)(P:0<M)(N:ℕ):ℝ:=
  terminalSd N 1 (fun i:Fin (2*N)=>geomSuccess (boltzTilt M P) i.val)
theorem original_wing_sd_exact {M:ℝ}(P:0<M)(N:ℕ)(npos:0<N):
    originalWingSd M P N=M*sqrt (∑j∈range (2*N),cellSD (((j:ℝ)+1)/M)^2):=by
  let p:=fun i:Fin (2*N)=>geomSuccess (boltzTilt M P) i.val
  let w:=scaleWeights N 1
  let V:=∑j∈range (2*N),cellSD (((j:ℝ)+1)/M)^2
  have n0:0<(N:ℝ):=by exact_mod_cast npos
  have U:0≤rowVariance p w:=sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (geoVar_nonneg _))
  have V0:0≤V:=sum_nonneg (fun i _=>sq_nonneg _)
  have f (i:Fin (2*N)):(N:ℝ)^2*(w i^2*geoVar (p i))=M^2*cellSD (((i:ℝ)+1)/M)^2:=by
    let x:=((i:ℝ)+1)/M
    have xp:0<x:=by dsimp only [x];positivity
    have ps:p i=expSuccess x xp:=by exact boltzmann_success_as_exp M P i.val
    have co (u:unitInterval)(t:ℝ):((letterVariance u t:NNReal):ℝ)=t^2*geoVar u:=rfl
    rw [←exact_cell_variance xp,←ps,co]
    simp only [w,scaleWeights,Nat.cast_one]
    dsimp only [x];field_simp [P.ne',n0.ne'];ring
  have eq:(N:ℝ)^2*rowVariance p w=M^2*V:=by
    unfold rowVariance V
    rw [mul_sum,←Fin.sum_univ_eq_sum_range,mul_sum]
    exact sum_congr rfl fun i _=>f i
  have E:((N:ℝ)*sqrt (rowVariance p w))^2=(M*sqrt V)^2:=by
    rw [mul_pow,mul_pow,Real.sq_sqrt U,Real.sq_sqrt V0];exact eq
  change (N:ℝ)*sqrt (rowVariance p w)=M*sqrt V
  nlinarith only [E,mul_nonneg n0.le (sqrt_nonneg (rowVariance p w)),mul_nonneg P.le (sqrt_nonneg V)]

theorem positive_wing_scale (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop)
    (N:ℕ→ℕ)(hp:∀n,0<N n){b:ℝ}(bp:0<b)(scale:Tendsto (fun n=>((2*N n:ℕ):ℝ)/M n) atTop (𝓝 b)):
    0<sqrt (clock b) ∧ Tendsto (fun n=>originalWingSd (M n) (P n) (N n)/(M n*sqrt (M n)))
      atTop (𝓝 (sqrt (clock b))):=by
  refine ⟨Real.sqrt_pos.mpr (clock_positive bp),?_⟩
  have T:=Real.continuous_sqrt.continuousAt.tendsto.comp (true_clock_limit M P large (fun n=>2*N n) bp scale)
  apply T.congr';filter_upwards with n
  let V:=∑i∈range (2*N n),cellSD (((i:ℝ)+1)/M n)^2
  change sqrt (V/M n)=_
  rw [original_wing_sd_exact (P n) (N n) (hp n),Real.sqrt_div (sum_nonneg fun _ _=>sq_nonneg _)]
  field_simp [(P n).ne']
#print axioms positive_wing_scale
end KiwiLean.R007.BlockFourier

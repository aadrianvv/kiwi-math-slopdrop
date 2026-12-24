import KiwiLean.R007.ExponentialFiberTilt
import KiwiLean.R007.UniversalFiberReserve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Global uniform integrability of the price of the actual integer area,
including unbounded Durfee sides and d=0. Large sides each contain
one macroscopic reserve, while small sides are exponentially tilted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

def sideCut:ℝ:=min 1 (continuumArea b / (16*(1+log 2)))
theorem cut_pos : 0<sideCut:=lt_min zero_lt_one (div_pos continuum_area_at_center_pos
  (mul_pos (by norm_num) (by linarith only [Real.log_pos (by norm_num : (1:ℝ)<2)])))
theorem cut_le_one:sideCut≤1:=min_le_left .. 
theorem cut_allow:sideCut*(4*log 2+1)≤continuumArea b/2:=by
  have lg:=Real.log_pos (by norm_num : (1:ℝ)<2)
  have L:sideCut≤continuumArea b/(16*(1+log 2)):=min_le_right .. 
  have H:0<16*(1+log 2):=by linarith
  have D:=(le_div_iff₀ H).mp L
  have J:sideCut*(4*log 2+1)≤sideCut*(8*(1+log 2)):=mul_le_mul_of_nonneg_left (by linarith) cut_pos.le
  linarith only [D,J]

theorem low_fibre_exp (n d:ℕ)(npos:0<n)(small:(d:ℝ)≤sideCut*temperature n):
    (pairLaw (boltzTilt (temperature n) (temperature_pos n)) d).real (sizeFiber n d)≤
      exp (-(continuumArea b/4)*temperature n):=by
  let M:=temperature n;let A:=continuumArea b
  have P:0<M:=temperature_pos n
  have AP:0<A:=continuum_area_at_center_pos
  have sz:M^2*A=(n:ℝ):=temperature_size n npos
  have d0:0≤(d:ℝ):=Nat.cast_nonneg _
  have dm:(d:ℝ)≤M:=small.trans ((mul_le_mul_of_nonneg_right cut_le_one P.le).trans_eq (one_mul M))
  have ds:(d:ℝ)^2≤sideCut*M^2:=by
    calc _=(d:ℝ)*(d:ℝ):=sq _
         _≤(sideCut*M)*M:=mul_le_mul small dm d0 (mul_nonneg cut_pos.le P.le)
         _=_:=by ring
  have l0:0≤log 2:=Real.log_nonneg (by norm_num)
  have aa:sideCut≤A:=by
    have H:=cut_allow
    have hz:=mul_nonneg cut_pos.le l0
    change sideCut*(4*log 2+1)≤A/2 at H
    nlinarith only [H,hz,AP]
  have F:d^2≤n:=by
    have H:=(ds.trans (mul_le_mul_of_nonneg_right aa (sq_nonneg M)))
    rw [mul_comm A,sz] at H
    exact_mod_cast H
  apply (true_small_side_tilt M P n d).trans (exp_le_exp.mpr ?_)
  rw [Nat.cast_sub F,Nat.cast_pow,←sz]
  have H:2*(d:ℝ)*log 2+(A/4)*M≤(M^2*A-(d:ℝ)^2)/(2*M):=by
    apply (le_div_iff₀ (mul_pos (by norm_num) P)).mpr
    have pos:0≤4*M*log 2:=by positivity
    have h1:=mul_le_mul_of_nonneg_right small pos
    have h2:=mul_le_mul_of_nonneg_right cut_allow (sq_nonneg M)
    change sideCut*(4*log 2+1)*M^2≤A/2*M^2 at h2
    nlinarith only [h1,h2,ds]
  change 2*(d:ℝ)*log 2-(M^2*A-(d:ℝ)^2)/(2*M)≤-(A/4)*M
  linarith only [H]

theorem scaled_fibre_uniform : ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀d:ℕ,
    (temperature n*sqrt (temperature n))*(pairLaw (boltzTilt (temperature n) (temperature_pos n)) d).real (sizeFiber n d)≤C:=by
  let η:=sideCut
  let a:=4/η
  have ep:0<η:=cut_pos
  have ah:1≤a:=by apply (le_div_iff₀ ep).mpr;linarith only [cut_le_one,show η=sideCut from rfl]
  let C:=1+reservationConstant 1*a^2
  have C1:1≤C:=by dsimp only [C];linarith only [mul_nonneg (reservationConstant_pos 1).le (sq_nonneg a)]
  refine ⟨C,zero_lt_one.trans_le C1,?_⟩
  have decay: Tendsto (fun n=>temperature n^(2:ℝ)*exp (-(continuumArea b/4)*temperature n)) atTop (𝓝 0):=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 _ (div_pos continuum_area_at_center_pos (by norm_num))).comp temperature_large
  filter_upwards [temperature_large.eventually_ge_atTop (4/η),temperature_large.eventually_ge_atTop 1,
    decay.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_ge_atTop 1] with n nh mh eh hn
  let M:=temperature n
  have P:0<M:=temperature_pos n
  have sm:sqrt M≤M:=Real.sqrt_le_self_iff.mpr (Or.inr mh)
  intro d
  by_cases h:(d:ℝ)≤η*M
  · have H:=low_fibre_exp n d hn h
    apply (mul_le_mul_of_nonneg_left H (mul_nonneg P.le (sqrt_nonneg M))).trans
    apply le_trans _ (eh.le.trans C1)
    rw [Real.rpow_two];apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left sm P.le).trans_eq (sq M).symm
  · let N:=⌊η*M/2⌋₊
    have four:4≤η*M:=((div_le_iff₀ ep).mp nh).trans_eq (mul_comm M η)
    have np:(0:ℝ)<N:=by have z:=Nat.lt_floor_add_one (η*M/2);change _<(⌊η*M/2⌋₊:ℝ);linarith
    have N0:0<N:=by exact_mod_cast np
    have L:((N:ℕ):ℝ)≤η*M/2:=Nat.floor_le (by positivity)
    have Nfit:2*N≤d:=by
      have z:2*(N:ℝ)≤(d:ℝ):=by linarith only [L,lt_of_not_ge h]
      exact_mod_cast z
    have nm:2*(N:ℝ)≤M:=by
      have z:η*M≤1*M:=mul_le_mul_of_nonneg_right cut_le_one P.le
      linarith only [L,z]
    have len:((2*N:ℕ):ℝ)≤1*M:=by push_cast;simpa only [one_mul] using nm
    have O:=original_fibre_cap M P 1 n d N N0 Nfit len
    have lo:η*M/4≤(N:ℝ):=by have z:=Nat.lt_floor_add_one (η*M/2);change _≤(⌊η*M/2⌋₊:ℝ);linarith
    have ma:M≤a*(N:ℝ):=by
      change M≤4/η*(N:ℝ);rw [div_mul_eq_mul_div];apply (le_div_iff₀ ep).mpr;linarith only [lo,mul_comm M η]
    have ms:sqrt M≤a*sqrt (N:ℝ):=by
      have right:0≤a*sqrt (N:ℝ):=mul_nonneg (zero_le_one.trans ah) (sqrt_nonneg _)
      apply (Real.sqrt_le_iff).mpr;refine ⟨right,?_⟩
      rw [mul_pow,Real.sq_sqrt np.le]
      exact ma.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg (zero_le_one.trans ah) (sub_nonneg.mpr ah)]) np.le)
    apply (mul_le_mul_of_nonneg_left O (mul_nonneg P.le (sqrt_nonneg M))).trans
    calc _=(M*sqrt M)*reservationConstant 1/((N:ℝ)*sqrt (N:ℝ)):=by ring
         _≤reservationConstant 1*a^2:=by
           apply (div_le_iff₀ (mul_pos np (sqrt_pos.mpr np))).mpr
           have e:=mul_le_mul ma ms (sqrt_nonneg _) (mul_nonneg (zero_le_one.trans ah) np.le)
           nlinarith only [mul_le_mul_of_nonneg_right e (reservationConstant_pos 1).le]
         _≤C:=by dsimp only [C];linarith
#print axioms scaled_fibre_uniform
end KiwiLean.R007.SideCLT

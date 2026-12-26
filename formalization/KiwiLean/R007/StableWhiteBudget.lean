import KiwiLean.R007.StableEarlyDyadic
import KiwiLean.R007.PhysicalGroupHighMoments
import KiwiLean.R007.PhysicalCellScale
import Mathlib.Analysis.MeanInequalitiesPow
/-! Correct the artificial seed's Gaussian variance without sacrificing
the path exponent. The average absolute value of all the Gaussian
increments has uniform moments, even before using their independence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real
open scoped ENNReal MeasureTheory ProbabilityTheory

def gaussianAverage {d:ℕ}(z:Fin d→ℝ):ℝ:=∑i,(1/(d:ℝ))*|z i|
theorem gaussian_average_moment {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {d:ℕ}(dp:0<d)(Z:Fin d→Ω→ℝ)(mZ:∀i,Measurable (Z i))
    (law:∀i,HasLaw (Z i) (gaussianReal 0 1) P)(p:ℕ):
    let A:=fun x=>gaussianAverage (fun i=>Z i x)
    Integrable (fun x=>(A x)^p) P ∧ (∫x,(A x)^p ∂P)≤normalMoment p:=by
  intro A
  let c:ℝ:=1/(d:ℝ)
  let B:=fun x=>∑i:Fin d,c*|Z i x|^p
  have P0:0<(d:ℝ):=by exact_mod_cast dp
  have c0:0≤c:=by dsimp only [c];positivity
  have W:(∑_i:Fin d,c)=1:=by simp [c,P0.ne']
  have D(x:Ω):(A x)^p≤B x:=Real.pow_arith_mean_le_arith_mean_pow univ (fun _=>c) (fun i=>|Z i x|)
    (fun _ _=>c0) W (fun _ _=>abs_nonneg _) p
  have z0:MemLp (fun z:ℝ=>z) p (gaussianReal 0 1):=memLp_id_gaussianReal' p (by simp)
  have I(i:Fin d):Integrable (fun x=>c*|Z i x|^p) P:=((law i).integrable_comp (f:=fun z:ℝ=>|z|^p)
    (by simpa only [Real.norm_eq_abs] using z0.integrable_norm_pow')).const_mul c
  have BI:Integrable B P:=integrable_finsetSum _ (fun i _=>I i)
  have mA:Measurable A:=by unfold A gaussianAverage;fun_prop
  have A0 (x:Ω):0≤A x:=sum_nonneg (fun _ _=>mul_nonneg c0 (abs_nonneg _))
  have AI:Integrable (fun x=>(A x)^p) P:=BI.mono' (mA.pow_const p).aestronglyMeasurable
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (pow_nonneg (A0 x) p)];exact D x))
  have L (i:Fin d):(∫x,|Z i x|^p ∂P)=normalMoment p:=(law i).integral_comp (f:=fun z:ℝ=>|z|^p) (by fun_prop)
  refine ⟨AI,(integral_mono AI BI D).trans_eq ?_⟩
  unfold B;rw [integral_finsetSum _ (fun i _=>I i)]
  simp_rw [integral_const_mul,L];rw [←sum_mul,W,one_mul]

theorem stable_seed_white_cost {d:ℕ}(dp:0<d) (z:Fin d→ℝ) (s:Finset (Fin d)):
    |(cellSD (1/(d:ℝ))-1)*∑i∈s,z i|≤gaussianAverage z:=by
  have D:0<(d:ℝ):=by exact_mod_cast dp
  have O:1≤(d:ℝ):=by exact_mod_cast dp
  have H:=cell_sd_cost (by positivity:0<(1/(d:ℝ))) ((div_le_iff₀ D).mpr (by simpa using O))
  rw [abs_mul]
  calc _≤(1/(d:ℝ))*∑i∈s,|z i|:=mul_le_mul H (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
       _≤(1/(d:ℝ))*∑i:Fin d,|z i|:=mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (subset_univ s) (fun _ _ _=>abs_nonneg _)) (by positivity)
       _=gaussianAverage z:=by rw [mul_sum];rfl

theorem stable_early_reference (L:ℕ)(lp:0<L):
    ∀ᵐx ∂expNoise L,∀(M:ℝ)(mp:0<M)(_early:(L:ℝ)^2≤M)(s:Finset (Fin L))(z:Fin L→ℝ),
    let U:=∑i∈s,(((L:ℝ)+i.val)/M)*centeredGeo (expSuccess (((L:ℝ)+i.val)/M) (by positivity)) (rounded (((L:ℝ)+i.val)/M) (x i))
    let V:=∑i∈s,(1/(L:ℝ))*centeredGeo (expSuccess (1/(L:ℝ)) (by positivity)) (rounded (1/(L:ℝ)) (x i))
    let N:=∑i∈s,z i
    |U-N|≤|V-cellSD (1/(L:ℝ))*N|+3+gaussianAverage z:=by
  filter_upwards [stable_early_price L lp] with x D M mp early s z U V N
  have A:|U-V|≤3:=D M mp early s
  have C:|cellSD (1/(L:ℝ))*N-N|≤gaussianAverage z:=by
    rw [←sub_one_mul];exact stable_seed_white_cost lp z s
  have T:=(abs_sub_le U V N).trans (add_le_add A (abs_sub_le V (cellSD (1/(L:ℝ))*N) N))
  linarith only [T,C]

#print axioms gaussian_average_moment
#print axioms stable_early_reference
end KiwiLean.R007.BlockFourier

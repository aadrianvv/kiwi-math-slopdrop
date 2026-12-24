import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! Genuine, non-asymptotic lower-tail bound for the number of good
independent candidate pairs in an arbitrary iid (possibly atomic) ensemble.
There is no moment assumption on the coefficient distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal ProbabilityTheory
def goodSites {X:Type*} (N:ℕ) (g:Set X) (v:Fin N→X):Finset (Fin N):=by
  classical
  exact univ.filter (fun i=>v i∈g)
theorem good_sites_chebyshev {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsProbabilityMeasure ν]
    (G:Set X) (hg:MeasurableSet G) (hp:0<ν.real G) (N:ℕ) (hN:0<N):
    (Measure.pi (fun _:Fin N=>ν)).real {v|((goodSites N G v).card:ℝ)<(N:ℝ)*ν.real G/2} ≤ 4/((N:ℝ)*ν.real G):=by
  classical
  let μ:=Measure.pi (fun _:Fin N=>ν)
  let A:=fun (i:Fin N)=> (fun v:Fin N→X=>v i) ⁻¹' G
  let Z:=fun (i:Fin N)=>(A i).indicator (1:(Fin N→X)→ℝ)
  let S:=∑i:Fin N,Z i
  have am(i:Fin N):MeasurableSet (A i):=hg.preimage (measurable_pi_apply i)
  have L(i:Fin N):MemLp (Z i) 2 μ:=memLp_indicator_const _ (am i).nullMeasurableSet _ (Or.inr (measure_ne_top μ _))
  have E(i:Fin N):μ[Z i]=ν.real G:=by
    rw [show μ[Z i]=μ.real (A i) from integral_indicator_one (am i)]
    simp only [measureReal_def,A,μ]
    rw [(measurePreserving_eval (fun _:Fin N=>ν) i).measure_preimage hg.nullMeasurableSet]
  have V(i:Fin N):Var[Z i;μ]≤ν.real G:=by
    apply (variance_le_expectation_sq (L i).aestronglyMeasurable).trans_eq
    have H:(Z i)^2=Z i:=by funext w;by_cases g:w∈A i <;> simp [Z,g]
    rw [H,E]
  have ind:iIndepFun Z μ:=by
    convert! (iIndepFun_pi (μ:=fun _:Fin N=>ν) (X:=fun _:Fin N=>G.indicator (1:X→ℝ)) (fun _=>(measurable_one.indicator hg).aemeasurable)) using 1
  have es:μ[S]=(N:ℝ)*ν.real G:=by
    change ∫w,(∑i:Fin N,Z i) w ∂μ=_
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _=>(L i).integrable (by norm_num))]
    simp [E]
  have vs:Var[S;μ]≤(N:ℝ)*ν.real G:=by
    change Var[∑i:Fin N,Z i;μ] ≤ _
    rw [IndepFun.variance_sum (fun i _=>L i) (fun _ _ _ _ hij=>ind.indepFun hij)]
    exact (Finset.sum_le_sum (fun i _=>V i)).trans_eq (by simp)
  have cs(w:Fin N→X):S w=(goodSites N G w).card:=by
    simp only [S,Finset.sum_apply,Z,Set.indicator_apply,Pi.one_apply,A,Set.mem_preimage,
      Finset.sum_boole,goodSites]
  have P:0<(N:ℝ)*ν.real G:=mul_pos (by exact_mod_cast hN) hp
  have hinc:{v|((goodSites N G v).card:ℝ)<(N:ℝ)*ν.real G/2}⊆{v|(N:ℝ)*ν.real G/2≤|S v-μ[S]|}:=by
    intro w hw
    change (_:ℝ)≤_
    rw [es,cs,abs_of_nonpos (by change ((goodSites N G w).card:ℝ)<(N:ℝ)*ν.real G/2 at hw;linarith)]
    change ((goodSites N G w).card:ℝ)<(N:ℝ)*ν.real G/2 at hw
    linarith
  have z:=ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hinc).trans
    (meas_ge_le_variance_div_sq (memLp_finsetSum' _ (fun i _=>L i)) (half_pos P)))
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at z
  apply z.trans ((div_le_div_of_nonneg_right vs (sq_nonneg _)).trans_eq ?_)
  field_simp [P.ne'];ring
#print axioms good_sites_chebyshev
end KiwiLean.R033

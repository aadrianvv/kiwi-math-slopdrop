import KiwiLean.R007.GeometricBlockHighMoments
import KiwiLean.R007.PhysicalCellVector
/-! All orders, not just the transport MSE, for the raw sum difference
of an actual geometric chunk and its variance-matched Gaussian chunk.
This controls the high-order summands in the across-chunk Rosenthal estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Moments KiwiLean.R033

def normalMoment (p:ℕ):ℝ:=∫z,|z|^p ∂gaussianReal 0 1
theorem gaussian_moment_scale (v:NNReal) (p:ℕ):
    (∫z,|z|^p ∂gaussianReal 0 v)=(√(v:ℝ))^p*normalMoment p :=by
  let s:=√(v:ℝ)
  have D:(gaussianReal 0 1).map (fun z:ℝ=>s*z)=gaussianReal 0 v:=by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1;apply NNReal.coe_injective;simp [s]
  rw [←D,integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg (v:ℝ)),mul_pow,integral_const_mul,s,normalMoment]

def residualConst (p:ℕ):ℝ:=2^p*(prefixMomentConstant p+(exp 1)^p*normalMoment p)

theorem true_centered_chunk_prices {Ω:Type*} [MeasurableSpace Ω] {Q:Measure Ω} [IsProbabilityMeasure Q]
    (h:ℕ→ℝ) (hp:∀j,0<h j) (d k:ℕ) (dp:0<d) (cap:∀i∈range d,h i≤1) (kp:2≤k)(ke:Even k)
    (X:Ω→Fin d→ℕ)(G:Ω→Fin d→ℝ)
    (HX:MeasurePreserving X Q (blockLaw (fun i:Fin d=>expSuccess (h i.val) (hp _))))
    (HG:MeasurePreserving G Q (normalCells (fun j=>letterVariance (expSuccess (h j) (hp _)) (h j)) d)):
    let p:=fun j=>expSuccess (h j) (hp j)
    let T:=centeredStatistic (fun i:Fin d=>p i.val) (fun i=>h i.val)
    let D:=fun w=>T (X w)-rawNormalTotal (G w)
    Integrable (fun w=>|D w|^k) Q ∧
       (∫w,|D w|^k ∂Q)≤residualConst k*(sqrt (d:ℝ))^k:=by
  intro p T D
  let s:=sqrt (d:ℝ)
  have sp:0<s:=Real.sqrt_pos.mpr (by exact_mod_cast dp)
  let v:=fun j=>letterVariance (p j) (h j)
  let V:=∑i∈range d,v i
  let Tn:=centeredStatistic (fun i:Fin d=>p i.val) (fun i=>h i.val/s)
  have Tscale (z:Fin d→ℕ):T z=s*Tn z:=by
    dsimp only [T,Tn,centeredStatistic];rw [Finset.mul_sum];apply sum_congr rfl;intro j _
    field_simp [sp.ne']
  let Y:=fun w=>T (X w)
  let N:=fun w=>rawNormalTotal (G w)
  have YLaw:HasLaw (fun w=>Tn (X w)) (geometricChunk p (fun j=>h j/s) d) Q:=
    ((physical_letter_statistic p (fun j=>h j/s) d).comp HX).hasLaw
  have Gm:HasLaw N (gaussianReal 0 V) Q:=(gaussian_cells_total v d).fun_comp HG.hasLaw
  have mk:Measurable (fun z:ℝ=>|z|^k):=by fun_prop
  have E:=true_geometric_prefix_moment h hp dp k kp ke (t:=d) le_rfl
  have yID(w:Ω):|Y w|^k=s^k*|Tn (X w)|^k:=by
    dsimp only [Y];rw [Tscale,abs_mul,abs_of_pos sp,mul_pow]
  have Yi:Integrable (fun w=>|Y w|^k) Q:=by
    simp_rw [yID];exact (YLaw.integrable_comp E.1).const_mul _
  have B:(∫w,|Y w|^k ∂Q)≤s^k*prefixMomentConstant k:=by
    have eq:(∫a,|Tn (X a)|^k ∂Q)=moment (geometricChunk p (fun j=>h j/s) d) k:=
      YLaw.integral_comp (f:=fun z:ℝ=>|z|^k) mk.aestronglyMeasurable
    simp_rw [yID];rw [integral_const_mul,eq]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg sp.le k)
    exact (le_add_of_nonneg_left zero_le_one).trans E.2
  have nk:MemLp (fun z:ℝ=>z) (k:ℕ) (gaussianReal 0 V):=memLp_id_gaussianReal' k (by simp)
  have Gi:Integrable (fun w=>|N w|^k) Q:=Gm.integrable_comp (f:=fun z:ℝ=>|z|^k) (by simpa only [Real.norm_eq_abs] using nk.integrable_norm_pow')
  have Vs:(V:ℝ)≤(d:ℝ)*(exp 1)^2:=by
    simpa [V,v,p,chunkVariance] using (chunk_variance_bounds h hp d cap).2
  have sd:sqrt (V:ℝ)≤s*exp 1:=by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,show s^2=(d:ℝ) from Real.sq_sqrt (Nat.cast_nonneg d)]
    exact Vs
  have NM:0≤normalMoment k:=integral_nonneg (fun _=>by positivity)
  have A:(∫w,|N w|^k ∂Q)≤s^k*((exp 1)^k*normalMoment k):=by
    have eq:(∫w,|N w|^k ∂Q)=∫x,|x|^k ∂gaussianReal 0 V:=
      Gm.integral_comp (f:=fun z:ℝ=>|z|^k) mk.aestronglyMeasurable
    rw [eq,gaussian_moment_scale]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) sd k) NM).trans_eq (by ring)
  have mt:Measurable T:=measurable_of_countable _
  have mn:Measurable (@rawNormalTotal d):=by unfold rawNormalTotal;fun_prop
  have md:Measurable D:=(mt.comp HX.measurable).sub (mn.comp HG.measurable)
  have Z:∀w,|D w|^k≤2^k*(|Y w|^k+|N w|^k):=fun w=>by
    change |Y w-N w|^k≤_
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_upper (Y w) (-N w) k
  have FI:Integrable (fun w=>(2:ℝ)^k*(|Y w|^k+|N w|^k)) Q:=(Yi.add Gi).const_mul _
  have DI:Integrable (fun w=>|D w|^k) Q:=FI.mono' (mk.comp md).aestronglyMeasurable
    (ae_of_all _ fun w=>by rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)];exact Z w)
  refine ⟨DI,(integral_mono DI FI Z).trans ?_⟩
  rw [integral_const_mul,integral_add Yi Gi]
  exact (mul_le_mul_of_nonneg_left (add_le_add B A) (by positivity:(0:ℝ)≤2^k)).trans_eq (by unfold residualConst;ring)
#print axioms true_centered_chunk_prices
end KiwiLean.R007.BlockFourier

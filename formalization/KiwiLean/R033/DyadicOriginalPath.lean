import KiwiLean.R033.ActualDyadicGroup
import KiwiLean.R033.StitchedVector
import KiwiLean.R033.BlockSqrtPrice
/-! Genuine dyadic every-prefix coupling in the original coefficient
law with no power moment above two. Every finite vector has exactly its
original iid law, including atoms. The second-moment maximal error,
divided by the block length, is O((1+i)^(-gamma)). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory Topology ProbabilityTheory

theorem dyadic_original_path (ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν) (H0:(∫x,x ∂ν)=0) (H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ} (hg:0<γ) (mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∀ᶠ i:ℕ in atTop,∃P:Measure (PairPaths (2^i)), IsProbabilityMeasure P ∧
       MeasurePreserving Prod.fst P (Measure.pi (fun _:Fin (2^i)=>ν)) ∧
       MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin (2^i)=>gaussianReal 0 1)) ∧
       (∫v,pathLoss v ∂P) ≤ C*(2:ℝ)^i/((i:ℝ)+1)^γ:=by
  obtain ⟨C,c0,group⟩:=dyadic_original_group ν H H0 H2 hg mom
  let G:=gaussianReal 0 1
  let A:ℝ:=(2:ℝ)^27
  let B:=16*(A^2+3)
  let D:=16*((∫x,x^4 ∂G)+3)
  let L:=|logEnergy ν γ|
  have E0:0≤∫x,x^4 ∂G:=integral_nonneg (fun _=>by positivity)
  have D0:0≤D:=by dsimp only [D];positivity
  have B0:0≤B:=by dsimp only [B];positivity
  let F:=48*L+6*(4*C+(B+1)+(D+1))
  have F0:0<F:=by dsimp only [F,L];positivity
  refine ⟨F,F0,?_⟩
  filter_upwards [group,eventually_mesh_log γ] with i gi mi
  obtain ⟨Z,mz,z0,zz,zb,loss,Q,pQ,u,v,price⟩:=gi
  let _ : IsProbabilityMeasure Q:=pQ
  let l:=groupLength i
  let m:=groupCount i
  let k:ℝ:=meshSize i
  let s:=((i:ℝ)+1)^γ
  have lnat:0<l:=by dsimp [l,groupLength];positivity
  have l1:1≤(l:ℝ):=by exact_mod_cast lnat
  have m1:1≤(m:ℝ):=by exact_mod_cast (show 0<m by dsimp [m,groupCount];positivity)
  have sp:0<s:=Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨size,kp,kl,km,_,a0⟩:=dyadic_group_geometry i
  have ko:1≤k:=by
    change (1:ℝ)≤(meshSize i:ℝ)
    exact_mod_cast (show 1≤meshSize i from kp)
  have mk:k^4≤m:=by
    apply (pow_le_pow_right₀ ko (by norm_num:4≤96)).trans
    change (meshSize i:ℝ)^96≤(groupCount i:ℝ)
    exact_mod_cast km
  have lk:k^48≤l:=by
    apply (pow_le_pow_right₀ ko (by norm_num:48≤96)).trans
    change (meshSize i:ℝ)^96≤(groupLength i:ℝ)
    exact_mod_cast kl
  have z4:MemLp Z 4 ν:=MemLp.of_bound mz.aestronglyMeasurable _ (ae_of_all _ zb)
  have amax:4*exp (blockLog i) ≤ A*k^24:=by
    calc _ ≤ 4*((2:ℝ)^25*k^24):=mul_le_mul_of_nonneg_left a0 (by norm_num)
         _ = _ :=by dsimp only [A];ring
  have z4b:(∫x,Z x^4 ∂ν)≤ A^2*(l:ℝ):=by
    have j:=(bounded_innovation_moments ν Z mz (by positivity) zb zz).2
    calc _ ≤ (A*k^24)^2:=j.trans (pow_le_pow_left₀ (by positivity) amax _)
         _ = A^2*k^48:=by ring
         _ ≤ _ :=mul_le_mul_of_nonneg_left lk (sq_nonneg _)
  have gp:MemLp (fun x:ℝ=>x) 4 G:=memLp_id_gaussianReal' 4 (by norm_num)
  have gv:MemLp (fun x:ℝ=>x) 2 G:=gp.mono_exponent (by norm_num)
  have gz:(∫x,x ∂G)=0:=integral_id_gaussianReal
  have gs:(∫x,x^2 ∂G)=1:=by rw [←variance_of_integral_eq_zero gv.aemeasurable gz];exact variance_fun_id_gaussianReal
  obtain ⟨P,pP,pU,pV,pE⟩:=stitched_vector_coupling Q ν G lnat m _ _ u v Z mz H z4 gp H0 z0 gz zz gs
  have raw:(∫x,(x-Z x)^2 ∂ν)≤6*L/s:=by
    apply loss.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) sp.le
  let n:ℝ:=(m:ℝ)*(l:ℝ)
  have n0:0≤n:=by dsimp only [n];positivity
  have bm:16*((l:ℝ)*(∫x,Z x^4 ∂ν)+3*(l:ℝ)^2)≤B*(l:ℝ)^2:=by
    dsimp only [B];nlinarith only [mul_le_mul_of_nonneg_left z4b (show 0≤(l:ℝ) by positivity)]
  have dm:16*((l:ℝ)*(∫x,x^4 ∂G)+3*(l:ℝ)^2)≤D*(l:ℝ)^2:=by
    dsimp only [D]
    have t:0≤(l:ℝ)*((l:ℝ)-1):=mul_nonneg (by positivity) (sub_nonneg.mpr l1)
    nlinarith only [mul_nonneg t E0]
  have get {f b:ℝ}(b0:0≤b)(eq:f≤b*(l:ℝ)^2):
      √(((m:ℝ)+1)*f) ≤ (b+1)*n/s:=by
    calc _ ≤ √(((m:ℝ)+1)*(b*(l:ℝ)^2)):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left eq (by positivity))
         _ ≤ (b+1)*(l:ℝ)*m/k^2:=dyadic_sqrt_price m1 (by positivity) b0 (lt_of_lt_of_le zero_lt_one ko) mk
         _ = (b+1)*n/k^2:=by dsimp only [n];ring
         _ ≤ _ :=div_le_div_of_nonneg_left (by positivity) sp mi
  have cp:(∫y,(groupStatistic l (markedRow (fun z:GroupSample l=>z.1.2) Z y)-groupStatistic l y.2)^2 ∂Q)≤C/s:=
    price.trans (div_le_div_of_nonneg_left c0.le sp mi)
  have ed:(∫v,pathLoss v ∂P)≤F*n/s:=by
    calc _ ≤ _ :=pE
         _ ≤ 8*(m:ℝ)*l*(6*L/s)+6*(4*(m:ℝ)*l*(C/s)+(B+1)*n/s+(D+1)*n/s):=by
              gcongr
              · exact get B0 bm
              · exact get D0 dm
         _ = _ :=by dsimp only [F,n];ring
  have sized:m*l=2^i:=size
  have nr:n=(2:ℝ)^i:=by dsimp only [n];exact_mod_cast sized
  rw [nr] at ed
  exact sized ▸ (show ∃P:Measure (PairPaths (m*l)),IsProbabilityMeasure P ∧
       MeasurePreserving Prod.fst P (Measure.pi (fun _:Fin (m*l)=>ν)) ∧
       MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin (m*l)=>G)) ∧ (∫v,pathLoss v ∂P)≤F*(2:ℝ)^i/s from
       ⟨P,pP,pU,pV,ed⟩)
#print axioms dyadic_original_path
end KiwiLean.R033

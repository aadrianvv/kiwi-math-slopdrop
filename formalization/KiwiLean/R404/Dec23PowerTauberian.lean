import KiwiLean.R404.FlooredVolumeGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-! A density theorem on the actual integer grid. Mere regular variation
need not differentiate. Here a bound on the next two lattice differences,
not monotonicity of the masses, controls the Taylor remainder. -/
noncomputable section
namespace KiwiLean.R404
open Set Filter Real
open scoped Topology

/-- Identify a grid slope on every subsequence from the values and the
second-difference bound; the limiting slope is not an input. -/
theorem floored_slope_of_identified_values {F:ℝ→ℝ} {D x B r A:ℝ}
    (hr:0<r) (hrx:r≤x) (der:HasDerivAt F D x) (hB:0≤B)
    (j:ℕ) (M C:ℕ→ℝ) (q:ℕ→ℕ→ℝ) (pos:∀i,0<M i) (large:Tendsto M atTop atTop)
    (val:∀y∈Metric.ball x r,Tendsto (fun i=>scaled (M i) (C i) j (q i) ⌊M i*y⌋₊) atTop (𝓝 (F y)))
    (tight:∀ᶠ i in atTop,|scaled (M i) (C i) (j+1) (q i) ⌊M i*x⌋₊|≤A)
    (curv:∀y∈Metric.ball x r,∀ᶠ i in atTop,∀ k,
       min ⌊M i*x⌋₊ ⌊M i*y⌋₊≤k→k<max ⌊M i*x⌋₊ ⌊M i*y⌋₊→
       |scaled (M i) (C i) (j+2) (q i) k|≤B):
    Tendsto (fun i=>scaled (M i) (C i) (j+1) (q i) ⌊M i*x⌋₊) atTop (𝓝 D):=by
  let v:=fun i=>scaled (M i) (C i) (j+1) (q i) ⌊M i*x⌋₊
  change Tendsto v atTop (𝓝 D)
  apply tendsto_of_subseq_tendsto
  intro u hu
  have bd:∀ᶠ i:ℕ in atTop,v (u i)∈Icc (-A) A:=(hu.eventually tight).mono fun _ h=>abs_le.mp h
  obtain ⟨d,_,s,hs,ls⟩:=isCompact_Icc.tendsto_subseq' bd.frequently
  let w:=u∘s
  have inf:Tendsto w atTop atTop:=hu.comp hs.tendsto_atTop
  have dd:HasDerivAt F d x:=hasDerivAt_of_floored_limits hr hrx hB j
    (M∘w) (C∘w) (q∘w) (fun i=>pos _) (large.comp inf)
    (fun y hy=>(val y hy).comp inf) ls (fun y hy=>inf.eventually (curv y hy))
  exact ⟨s,dd.unique der ▸ ls⟩

private theorem scale_power {M:ℝ} (hm:0<M) (a:ℝ) (j:ℕ) (u:ℕ→ℝ) (k:ℕ):
    scaled M (M^(a-1)) j u k=M^(a+(j:ℝ))*diff j u k:=by
  rw [scaled,←Real.rpow_natCast,←Real.rpow_add hm]
  congr 2
  push_cast
  ring

/-- First finite-difference Tauberian theorem with the mathematically sharp
coefficient. The hypotheses are only on the scalar sequence, its two
derivative envelopes, and the given leading cumulative coefficient. -/
theorem power_tauberian_difference (u:ℕ→ℝ) {a L:ℝ} (ap:0≤a)
    (asym:Tendsto (fun n:ℕ=>(n:ℝ)^a*u n) atTop (𝓝 L))
    (first:∃ A:ℝ,∀ᶠ n:ℕ in atTop,(n:ℝ)^(a+1)*|diff 1 u n|≤A)
    (second:∃ B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(a+2)*|diff 2 u n|≤B):
    Tendsto (fun n:ℕ=>(n:ℝ)^(a+1)*diff 1 u n) atTop (𝓝 (-a*L)):=by
  let M:=fun n:ℕ=>((n+1:ℕ):ℝ)
  let C:=fun n:ℕ=>(M n)^(a-1)
  have mp (n:ℕ):0<M n:=Nat.cast_pos.mpr (Nat.succ_pos _)
  have mg:Tendsto M atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨A,hA⟩:=first
  obtain ⟨B,hB,bb⟩:=second
  have d:HasDerivAt (fun y:ℝ=>y^(-a)*L) (-a*L) 1:=by
    simpa only [Real.one_rpow,mul_one] using (Real.hasDerivAt_rpow_const (x:=1) (p:=-a) (Or.inl one_ne_zero)).mul_const L
  let U:=fun (_:ℕ)=>u
  have eq (n j k:ℕ):scaled (M n) (C n) j (U n) k=(M n)^(a+(j:ℝ))*diff j u k:=scale_power (mp n) a j u k
  have curB:0≤(4:ℝ)^(a+2)*B:=mul_nonneg (Real.rpow_nonneg (by norm_num) _) hB
  have val (y:ℝ) (hy:y∈Metric.ball (1:ℝ) (1/2)):
      Tendsto (fun i=>scaled (M i) (C i) 0 (U i) ⌊M i*y⌋₊) atTop (𝓝 (y^(-a)*L)):=by
    have dlt:=abs_lt.mp (show |y-1|<1/2 by simpa only [Metric.mem_ball,Real.dist_eq] using hy)
    have yp:0<y:=by linarith
    let N:=fun n:ℕ=>⌊M n*y⌋₊
    have ng:Tendsto N atTop atTop:=tendsto_nat_floor_atTop.comp (mg.atTop_mul_const yp)
    have ratio:Tendsto (fun n:ℕ=>(N n:ℝ)/M n) atTop (𝓝 y):=floor_grid_tendsto mp mg yp.le
    have h:=(ratio.rpow_const (p:=-a) (Or.inl yp.ne')).mul (asym.comp ng)
    refine h.congr' ?_
    filter_upwards [ng.eventually_gt_atTop 0] with n hn
    have np:0<(N n:ℝ):=Nat.cast_pos.mpr hn
    change ((N n:ℝ)/M n)^(-a)*((N n:ℝ)^a*u (N n))=_
    rw [eq,Real.div_rpow np.le (mp n).le,Real.rpow_neg np.le,Real.rpow_neg (mp n).le]
    simp only [Nat.cast_zero,add_zero,diff]
    field_simp [(Real.rpow_pos_of_pos np a).ne',(Real.rpow_pos_of_pos (mp n) a).ne']
    rfl
  have tight:∀ᶠ i in atTop,|scaled (M i) (C i) (0+1) (U i) ⌊M i*1⌋₊|≤A:=by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hA] with i hi
    rw [eq,mul_one,abs_mul,abs_of_nonneg (Real.rpow_nonneg (mp i).le _)]
    simpa only [M,Nat.floor_natCast,zero_add,Nat.cast_one] using hi
  have curv (y:ℝ) (hy:y∈Metric.ball (1:ℝ) (1/2)):∀ᶠ i in atTop,∀ k,
       min ⌊M i*1⌋₊ ⌊M i*y⌋₊≤k→k<max ⌊M i*1⌋₊ ⌊M i*y⌋₊→
       |scaled (M i) (C i) (0+2) (U i) k|≤(4:ℝ)^(a+2)*B:=by
    have yy:=abs_lt.mp (show |y-1|<1/2 by simpa only [Metric.mem_ball,Real.dist_eq] using hy)
    have yy':(1:ℝ)/2≤y:=by linarith
    obtain ⟨K,hK⟩:=eventually_atTop.mp bb
    have ng:Tendsto (fun i=>⌊M i*(1/2:ℝ)⌋₊) atTop atTop:=tendsto_nat_floor_atTop.comp (mg.atTop_mul_const (by norm_num))
    filter_upwards [mg.eventually_ge_atTop 4,ng.eventually_ge_atTop K] with i hi cut k lo _
    have fl:⌊M i*(1/2:ℝ)⌋₊≤k:=(le_min
        (Nat.floor_mono (mul_le_mul_of_nonneg_left (by norm_num:(1:ℝ)/2≤1) (mp i).le))
        (Nat.floor_mono (mul_le_mul_of_nonneg_left yy' (mp i).le))).trans lo
    have ro:(M i)≤4*(k:ℝ):=by
      have hc:((⌊M i*(1/2:ℝ)⌋₊:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast fl
      have hh:=(Nat.lt_floor_add_one (M i*(1/2:ℝ))).trans_le (add_le_add hc (le_refl (1:ℝ)))
      linarith only [hh,hi]
    rw [eq,abs_mul,abs_of_nonneg (Real.rpow_nonneg (mp i).le _)]
    change (M i)^(a+2)*|diff 2 u k|≤_
    calc _ ≤ (4*(k:ℝ))^(a+2)*|diff 2 u k|:=mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (mp i).le ro (by linarith)) (abs_nonneg _)
         _ = (4:ℝ)^(a+2)*((k:ℝ)^(a+2)*|diff 2 u k|):=by rw [Real.mul_rpow (by norm_num:(0:ℝ)≤4) (Nat.cast_nonneg _)];ring
         _ ≤ _:=mul_le_mul_of_nonneg_left (hK k (cut.trans fl)) (Real.rpow_nonneg (by norm_num) _)
  have out:=floored_slope_of_identified_values (r:=1/2) (by norm_num) (by norm_num) d curB 0 M C U mp mg val tight curv
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [eq,mul_one,M,Nat.floor_natCast,zero_add,Nat.cast_one] using out

#print axioms floored_slope_of_identified_values
#print axioms power_tauberian_difference
end KiwiLean.R404
end

import KiwiLean.R007.ExactMovingWindow
import KiwiLean.R007.ExactPairWindowLimit
/-! Genuine weakly converging lattice laws with a uniform two-step
gradient have a local *adjacent pair* Gaussian limit, without any
aperiodicity or odd/even balance assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Set Finset Real PartitionCurtiss
open scoped ENNReal NNReal Topology

theorem measure_nat_window (μ:Measure ℕ) [IsFiniteMeasure μ] (q k:ℕ):
    win (fun j=>μ.real {j}) q k=μ.real (Set.Ico q (q+k)):=by
  induction k with
  | zero=>simp [win]
  | succ k ih=>
    rw[win,sum_range_succ];change win (fun j=>μ.real {j}) q k+μ.real {q+k}= _
    rw[ih]
    have eq: Set.Ico q (q+(k+1))=Set.Ico q (q+k) ∪ {q+k}:=by ext x;simp only[Set.mem_Ico,Set.mem_union,Set.mem_singleton_iff];omega
    have H:Disjoint (Set.Ico q (q+k)) {q+k}:=by apply Set.disjoint_left.mpr;rintro x hx rfl;exact lt_irrefl _ hx.2
    rw[eq,measureReal_union H (measurableSet_singleton _)]

theorem naturals_to_window (μ:Measure ℕ)[IsFiniteMeasure μ] (q k:ℕ) (s y:ℝ)(sp:0<s):
    win (fun j=>μ.real {j}) q k=
      (μ.map (fun j:ℕ=>((j:ℝ)-y)/s)).real (Set.Ico (((q:ℝ)-y)/s) (((q:ℝ)+k-y)/s)):=by
  rw [measure_nat_window,measureReal_def,measureReal_def,Measure.map_apply (measurable_of_countable _) measurableSet_Ico]
  congr 2
  ext j
  change (q≤j ∧ j<q+k) ↔ ((q:ℝ)-y)/s≤((j:ℝ)-y)/s ∧ ((j:ℝ)-y)/s<((q:ℝ)+k-y)/s
  simp only [div_le_div_iff_of_pos_right sp,div_lt_div_iff_of_pos_right sp,sub_le_sub_iff_right,sub_lt_sub_iff_right,←Nat.cast_add,Nat.cast_le,Nat.cast_lt]

theorem width_to_scale {δ:ℝ} (dp:0<δ) (s:ℕ→ℝ) (high:Tendsto s atTop atTop):
    Tendsto (fun n=>(⌊δ*s n⌋₊:ℝ)/s n) atTop (𝓝 δ):=by
  have large := high.const_mul_atTop dp
  have H := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp large
  have D:=H.mul_const δ
  rw[one_mul] at D
  apply D.congr
  intro n
  change (⌊δ*s n⌋₊:ℝ)/(δ*s n)*δ= (⌊δ*s n⌋₊:ℝ)/s n
  by_cases z:s n=0
  · simp [z]
  · field_simp [dp.ne',z]

theorem lattice_window_average (P:ℕ→ProbabilityMeasure ℕ)(r:ℕ→ℕ)(s y:ℕ→ℝ)
    (sp:∀n,0<s n)(high:Tendsto s atTop atTop)
    (μ:ℕ→ProbabilityMeasure ℝ)(push:∀n, (μ n:Measure ℝ)=(P n:Measure ℕ).map (fun j:ℕ=>((j:ℝ)-y n)/s n))
    (ν:ProbabilityMeasure ℝ)[NullSingletonClass (ν:Measure ℝ)](weak:Tendsto μ atTop (𝓝 ν))
    {x:ℝ}(rx:Tendsto (fun n=>((r n:ℝ)-y n)/s n) atTop (𝓝 x))
    {δ:ℝ}(dp:0<δ):
    Tendsto (fun n=>win (fun k=>(P n:Measure ℕ).real {k}) (r n) ⌊δ*s n⌋₊) atTop
      (𝓝 ((ν:Measure ℝ).real (Set.Ico x (x+δ)))):=by
  let k:=fun n=>⌊δ*s n⌋₊
  have stop:Tendsto (fun n=>((r n:ℝ)+k n-y n)/s n) atTop (𝓝 (x+δ)):=by
    apply (rx.add (width_to_scale dp s high)).congr
    intro n;change ((r n:ℝ)-y n)/s n+(k n:ℝ)/s n=((r n:ℝ)+k n-y n)/s n;ring
  apply (PartitionCurtiss.moving_window_price μ ν weak _ _ (by linarith: x<x+δ) rx stop).congr
  intro n;rw[push n];exact (naturals_to_window _ _ _ _ _ (sp n)).symm

theorem Gaussian_pair_local_limit (P:ℕ→ProbabilityMeasure ℕ)(r:ℕ→ℕ)(s y:ℕ→ℝ)
    (sp:∀n,0<s n)(high:Tendsto s atTop atTop)
    (μ:ℕ→ProbabilityMeasure ℝ)(push:∀n, (μ n:Measure ℝ)=(P n:Measure ℕ).map (fun j:ℕ=>((j:ℝ)-y n)/s n))
    (m:ℝ) (v:ℝ≥0)(vp:v≠0)
    (weak:Tendsto μ atTop (𝓝 (⟨gaussianReal m v,inferInstance⟩:ProbabilityMeasure ℝ)))
    {x:ℝ}(rx:Tendsto (fun n=>((r n:ℝ)-y n)/s n) atTop (𝓝 x))
    {C:ℝ}(cp:0≤C)
    (G:ℕ→ℝ)(gp:∀n,0≤G n)
    (grad:∀n j,|(P n:Measure ℕ).real {j+2}-(P n:Measure ℕ).real {j}|≤G n)
    (bound:∀ᶠ n in atTop,s n^2*G n≤C):
    Tendsto (fun n=>s n*((P n:Measure ℕ).real {r n}+(P n:Measure ℕ).real {r n+1})) atTop
       (𝓝 (2*gaussianPDFReal m v x)):=by
  let ν:ProbabilityMeasure ℝ:=⟨gaussianReal m v,inferInstance⟩
  let _ : NullSingletonClass (ν:Measure ℝ) := nullSingletonClass_gaussianReal vp
  let F:=fun δ:ℝ=>2*((ν:Measure ℝ).real (Set.Ico x (x+δ))/δ)
  have f0:Tendsto F (𝓝[>] 0) (𝓝 (2*gaussianPDFReal m v x)):=
    (one_sided_gaussian_density m x v vp).const_mul 2
  have plus:Tendsto (fun n=>((↑(r n+1):ℝ)-y n)/s n) atTop (𝓝 x):=by
    have I:=rx.add (tendsto_const_nhds.div_atTop high : Tendsto (fun n=>(1:ℝ)/s n) atTop (𝓝 0))
    rw[add_zero] at I
    refine I.congr (fun n=>?_); change ((r n:ℝ)-y n)/s n+1/s n=_
    push_cast;ring
  refine local_pair_from_windows cp (fun n k=>(P n:Measure ℕ).real {k}) r s _ sp G gp grad bound
      (fun δ n=>⌊δ*s n⌋₊) ?_ F f0 ?_ (fun _=>rfl)
  · intro δ dp
    filter_upwards [(tendsto_nat_floor_atTop.comp (high.const_mul_atTop dp)).eventually (eventually_ge_atTop 1)] with n hn
    exact ⟨hn,Nat.floor_le (mul_nonneg dp.le (sp n).le)⟩
  · intro δ dp
    have A:=lattice_window_average P r s y sp high μ push ν weak rx dp
    have B:=lattice_window_average P (fun n=>r n+1) s y sp high μ push ν weak plus dp
    have T:=(A.add B).div (width_to_scale dp s high) dp.ne'
    have J : ((ν:Measure ℝ).real (Set.Ico x (x+δ))+(ν:Measure ℝ).real (Set.Ico x (x+δ)))/δ=F δ := by dsimp[F];ring
    rw[J] at T
    apply T.congr
    intro n
    change ((_+_)/((⌊δ*s n⌋₊:ℝ)/s n))=_
    simp only[div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

#print axioms lattice_window_average
#print axioms Gaussian_pair_local_limit
end KiwiLean.R007.PartitionSmooth

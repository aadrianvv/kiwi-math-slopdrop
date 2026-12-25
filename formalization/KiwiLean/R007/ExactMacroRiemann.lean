import KiwiLean.R007.PhysicalVarianceRiemann
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Genuine moving-end Riemann sums at the original physical scale.
The test is continuous; differentiability is not required, so all
finite combinations of the cut kernels min(x,u) retain their kinks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology Interval

def knot(M:ℝ)(L i:ℕ):ℝ:=((L:ℝ)+(i:ℝ))/M
def rightSum(M:ℝ)(L w:ℕ)(f:ℝ→ℝ):ℝ:= (∑i∈range w,f (knot M L (i+1)))/M

theorem knot_width(M:ℝ)(L i:ℕ):knot M L (i+1)-knot M L i=1/M:=by unfold knot;push_cast;ring

theorem finite_right_error {M η:ℝ}(mp:0<M)(L w:ℕ)(f:ℝ→ℝ)(fc:Continuous f)
    (modulus:∀i<w,∀x∈Ioc (knot M L i) (knot M L (i+1)),|f (knot M L (i+1))-f x|≤η):
    |rightSum M L w f-(∫x in knot M L 0..knot M L w,f x)|≤(w:ℝ)/M*η:=by
  let c:=knot M L
  have E(i:ℕ):c (i+1)-c i=1/M:=knot_width ..
  have B(i:ℕ)(hi:i<w):|f (c (i+1))/M-(∫x in c i..c (i+1),f x)|≤η/M:=by
    have asc:c i≤c (i+1):=sub_nonneg.mp ((by positivity:0≤1/M).trans_eq (E i).symm)
    have h:∀x∈Ι (c i) (c (i+1)),‖f (c (i+1))-f x‖≤η:=by
      rw [uIoc_of_le asc];exact fun x hx=>by simpa only[Real.norm_eq_abs] using modulus i hi x hx
    have K:=intervalIntegral.norm_integral_le_of_norm_le_const h
    rw [intervalIntegral.integral_sub intervalIntegrable_const (fc.intervalIntegrable _ _),
       intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,E,
       abs_of_nonneg (by positivity:0≤1/M)] at K
    convert K using 2 <;> ring
  have T:=intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (f:=f) (a:=c) (n:=w)
    (fun j _=>fc.intervalIntegrable _ _)
  change |(∑i∈range w,f (c (i+1)))/M-(∫x in c 0..c w,f x)| ≤ _
  rw [←T,sum_div,←sum_sub_distrib]
  calc _≤∑i∈range w,|f (c (i+1))/M-(∫x in c i..c (i+1),f x)|:=abs_sum_le_sum_abs _ _
       _≤∑_i∈range w,η/M:=sum_le_sum fun i hi=>B i (mem_range.mp hi)
       _=_:=by simp;ring

theorem physical_right_sum_limit (M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ){a b:ℝ}
    (left:Tendsto (fun n=>knot (M n) (L n) 0) atTop (𝓝 a))
    (right:Tendsto (fun n=>knot (M n) (L n) (w n)) atTop (𝓝 b))
    (f:ℝ→ℝ)(fc:Continuous f):
    Tendsto (fun n=>rightSum (M n) (L n) (w n) f) atTop (𝓝 (∫x in a..b,f x)):=by
  let c:=fun n=>knot (M n) (L n)
  let I:=fun x:ℝ=>∫y in (0:ℝ)..x,f y
  have ic:Continuous I:=intervalIntegral.continuous_primitive (fun _ _=>fc.intervalIntegrable _ _) 0
  have sub(x y:ℝ):I y-I x=∫u in x..y,f u:=by
    exact (intervalIntegral.integral_interval_sub_left (fc.intervalIntegrable _ _) (fc.intervalIntegrable _ _))
  have J:Tendsto (fun n=>∫y in c n 0..c n (w n),f y) atTop (𝓝 (∫x in a..b,f x)):=by
    simp_rw [←sub];exact (ic.continuousAt.tendsto.comp right).sub (ic.continuousAt.tendsto.comp left)
  apply J.congr_dist
  let B:=max (1:ℝ) (b+1)
  have bp:0<B:=zero_lt_one.trans_le (le_max_left ..)
  have gb:∀ᶠ n in atTop,c n (w n)≤B:=right.eventually (Iic_mem_nhds ((lt_add_one b).trans_le (le_max_right ..)))
  have inv:Tendsto (fun n=>1/M n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop large
  have UC:=isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ) B) fc.continuousOn
  apply Metric.tendsto_nhds.mpr;intro ε ep
  have tol:0<ε/(2*B):=div_pos ep (mul_pos (by norm_num) bp)
  obtain ⟨δ,dp,D⟩:=Metric.uniformContinuousOn_iff_le.mp UC (ε/(2*B)) tol
  filter_upwards [gb,inv.eventually (Iic_mem_nhds dp)] with n en hn
  have cut0(i:ℕ):0≤c n i:=div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (P n).le
  have mon:Monotone (c n):=by
    intro i j ij;apply div_le_div_of_nonneg_right _ (P n).le
    have H:(i:ℝ)≤(j:ℝ):=by exact_mod_cast ij
    linarith only[H]
  have H:=finite_right_error (η:=ε/(2*B)) (P n) (L n) (w n) f fc (fun i hi x hx=>by
    change x∈Ioc (c n i) (c n (i+1)) at hx
    have U:c n (i+1)≤B:=(mon (show i+1≤w n by omega)).trans en
    have V:dist (c n (i+1)) x≤δ:=by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2)]
      exact (sub_le_sub_left hx.1.le _).trans ((knot_width ..).le.trans hn)
    exact D _ ⟨cut0 _,U⟩ _ ⟨(cut0 i).trans hx.1.le,hx.2.trans U⟩ V)
  have W:(w n:ℝ)/M n≤B:=by
    apply le_trans _ en;apply div_le_div_of_nonneg_right _ (P n).le
    linarith only[(Nat.cast_nonneg (L n):0≤(L n:ℝ))]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  exact H.trans_lt ((mul_le_mul_of_nonneg_right W tol.le).trans_lt (by field_simp [bp.ne'];linarith))

#print axioms physical_right_sum_limit
end KiwiLean.R007.BlockFourier.MacroBridge



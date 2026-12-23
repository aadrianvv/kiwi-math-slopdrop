import KiwiLean.R404.Dec23LogFreeStripWindows
import KiwiLean.R404.Dec23LogFreeMaxArms
import KiwiLean.R404.Dec23MovingFisherFourier
/-! Genuine ordinary Fisher geometry and all cardinal finite differences
belong to the same log-free small-tilt window as the adaptive arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectangleCrossing BoardExposure RectPivotal
open scoped ENNReal Classical Topology

theorem log_free_fisher {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(p:ℝ→Icc (0:ℝ) 1)
    (small:Tendsto (fun R:ℝ=>|2*(p R:ℝ)-1| *R^(91/96:ℝ)) atTop (𝓝 0)):FisherGeometry p:=by
  obtain ⟨e,k,K,ep,kp,Kp,arm⟩:=log_free_translated_arms cp lim
  obtain ⟨f,q,fp,qp,W⟩:=log_free_two_color_strip_windows cp lim
  have q1:q≤1:=((W 1 (by decide) critical (by norm_num [critical];exact fp.le)).1.lower 1 (by decide) le_rfl).trans measureReal_le_one
  let a:=q^201
  have ap:0<a:=pow_pos qp _
  have a1:a≤1:=pow_le_one₀ qp.le q1
  refine ⟨K,k,a^4,a,a^4,a^4,a,1/4,Kp.le,kp,pow_pos ap _,ap,a1,pow_pos ap _,pow_pos ap _,ap,by norm_num,?_⟩
  have cutoff:=lt_min (lt_min ep fp) (by norm_num:(0:ℝ)<1/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),small.eventually (eventually_lt_nhds cutoff)] with R r1 good
  let u:=|2*(p R:ℝ)-1|
  have down(n:ℕ)(bound:(n:ℝ)≤R):u*(n:ℝ)^(91/96:ℝ)≤min (min e f) (1/2):=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) bound (by norm_num : (0:ℝ)≤91/96)) (abs_nonneg _)).trans good.le
  have bias:u≤1/2:=by
    have d:=down 1 (by simpa only [Nat.cast_one] using r1)
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using d.trans (min_le_right _ _)
  obtain ⟨lo,hi⟩:=abs_le.mp bias
  refine ⟨by linarith only [lo],by linarith only [hi],?_⟩
  intro s sp room
  have bound:(s:ℝ)≤R:=(by exact_mod_cast (show s≤4*s by omega) : (s:ℝ)≤((4*s:ℕ):ℝ)).trans room
  obtain ⟨red,black⟩:=W s sp (p R) (((down s bound).trans (min_le_left _ _)).trans (min_le_right _ _))
  have base(n:ℕ)(np:0<n)(ran:n≤4*s):=
    arm n np (p R) (((down n ((show (n:ℝ)≤((4*s:ℕ):ℝ) by exact_mod_cast ran).trans room)).trans (min_le_left _ _)).trans (min_le_left _ _)) 0
  apply fisher_from_true_strips (J:=100) _ _ red black sp (by omega) (by decide) (by decide) (by omega)
  · intro l lp ls;rw [←origin_fullPlaneArm_eq_radius lp];exact (base l lp ls).2
  · intro l lp ls;rw [←origin_fullPlaneArm_eq_radius lp];exact (base l lp ls).1

theorem log_free_upper_tail {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(p:ℝ→Icc (0:ℝ) 1)
    (small:Tendsto (fun R:ℝ=>|2*(p R:ℝ)-1| *R^(91/96:ℝ)) atTop (𝓝 0))
    (j:ℕ){a:ℝ}(ap:0<a):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ R:ℝ in atTop, ∀ n:ℕ, ⌊R^volumeExponent*a⌋₊≤n →
      R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (fullVolumeMass (p R)) n|≤B:=by
  have sides:∀s:ℕ,0<s→CrosscutTwoSides s:=fun _ hs r=>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  exact physical_fisher_upper_volume simpleOuterFaceBoundary sides p (log_free_fisher cp lim p small) j ap

def pickedBias (p:ℕ→Icc (0:ℝ) 1)(R:ℝ):Icc (0:ℝ) 1:=p ⌊R^volumeExponent⌋₊
def naturalScale (n:ℕ):ℝ:=(n:ℝ)^(48/91:ℝ)
theorem natural_power (n:ℕ):(naturalScale n)^volumeExponent=(n:ℝ):=by
  rw [naturalScale,←Real.rpow_mul (Nat.cast_nonneg _),show (48/91:ℝ)*volumeExponent=1 by norm_num [volumeExponent],Real.rpow_one]

theorem picked_tilt (p:ℕ→Icc (0:ℝ) 1)
    (small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    Tendsto (fun R:ℝ=>|2*(pickedBias p R:ℝ)-1| *R^(91/96:ℝ)) atTop (𝓝 0):=by
  let n:=fun R:ℝ=>⌊R^volumeExponent⌋₊
  have grows:Tendsto (fun R:ℝ=>R^volumeExponent) atTop atTop:=tendsto_rpow_atTop (by norm_num [volumeExponent])
  have ng:Tendsto n atTop atTop:=tendsto_nat_floor_atTop.comp grows
  apply squeeze_zero' _ _ (show Tendsto (fun R:ℝ=>2*(|2*(p (n R):ℝ)-1| *sqrt (n R))) atTop (𝓝 0) from
    by simpa only [mul_zero,Function.comp_def] using (small.comp ng).const_mul 2)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R rz;exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg rz _)
  · filter_upwards [eventually_ge_atTop (1:ℝ),ng.eventually_ge_atTop 1] with R r1 big
    have rz:0<R:=zero_lt_one.trans_le r1
    have vol:R^(91/96:ℝ)*R^(91/96:ℝ)=R^volumeExponent:=by rw [←Real.rpow_add rz];congr 1;norm_num [volumeExponent]
    have n1:1≤(n R:ℝ):=by exact_mod_cast big
    have root:R^(91/96:ℝ)≤2*sqrt (n R):=by
      apply (sq_le_sq₀ (Real.rpow_nonneg rz.le _) (by positivity)).mp
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n R)),vol,Nat.lt_floor_add_one (R^volumeExponent),n1]
    calc _≤|2*(p (n R):ℝ)-1| *(2*sqrt (n R)):=mul_le_mul_of_nonneg_left root (abs_nonneg _)
         _=_:=by ring

theorem log_free_cardinal_derivatives {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(p:ℕ→Icc (0:ℝ) 1)
    (small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0))(j:ℕ):
    ∃B:ℝ,0≤B ∧ ∀ᶠn:ℕ in atTop,∀m:ℕ,n≤m→
       (n:ℝ)^(96/91+(j:ℝ))*|diff j (fullVolumeMass (p n)) m|≤B:=by
  obtain ⟨B,B0,H⟩:=log_free_upper_tail cp lim (pickedBias p) (picked_tilt p small) j (by norm_num:(0:ℝ)<1)
  have grow:Tendsto naturalScale atTop atTop:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<48/91)).comp tendsto_natCast_atTop_atTop
  refine ⟨B,B0,?_⟩
  filter_upwards [grow.eventually H] with n hn
  intro m nm
  have bound:=hn m (by simpa only [natural_power,mul_one,Nat.floor_natCast] using nm)
  have pow:(naturalScale n)^(armExponent+volumeExponent*(1+(j:ℝ)))=(n:ℝ)^(96/91+(j:ℝ)):=by
    rw [naturalScale,←Real.rpow_mul (Nat.cast_nonneg _)];congr 1
    norm_num [armExponent,volumeExponent];ring
  simpa only [pow,pickedBias,natural_power,Nat.floor_natCast] using bound

#print axioms log_free_fisher
#print axioms log_free_cardinal_derivatives
end KiwiLean.R404.Triangular.RecordCross
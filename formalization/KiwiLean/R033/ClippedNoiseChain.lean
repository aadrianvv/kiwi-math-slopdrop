import KiwiLean.R033.DyadPathCore
/-! An actual physical Brownian integral for every partially retained final
frequency block, even a zero-length one. It is defined on the same path
space as the full-block height, not on a newly sampled shorter path. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal ProbabilityTheory Topology

def clipBrownRead (F:FBM (1/2))(a b t:ℝ)(w:F.Ω):ℝ:=
  if h:a<b then brownianPulse F h.le t w else 0

theorem clipBrownRead_lt (F:FBM (1/2)){a b:ℝ}(h:a<b):clipBrownRead F a b=brownianPulse F h.le:=by
  funext t w;exact dite_eq_left h
theorem clipBrownRead_not_lt (F:FBM (1/2)){a b:ℝ}(h:¬a<b):clipBrownRead F a b=(fun _ _=>0):=by
  funext t w;exact dite_eq_right h

def clipBrownWindow (F:FBM.{0} (1/2)){a b:ℝ}(ap:0<a)(ab:a≤b):PathLaw (windowKernel a b) where
  Ω:=F.Ω
  μ:=F.μ
  X:=clipBrownRead F a b
  meas:=by
    intro t;by_cases h:a<b
    · rw [clipBrownRead_lt F h];exact brownianPulse_meas F h.le t
    · rw [clipBrownRead_not_lt F h];exact measurable_const
  cont:=by
    intro w;by_cases h:a<b
    · rw [clipBrownRead_lt F h];exact brownianPulse_continuous F ap h w
    · rw [clipBrownRead_not_lt F h];exact continuous_const
  gaussian:=by
    by_cases h:a<b
    · rw [clipBrownRead_lt F h];exact brownianPulse_gaussian F h.le
    · rw [clipBrownRead_not_lt F h]
      have G:=brownianPulse_gaussian F (a:=1) (b:=2) (by norm_num)
      simpa only [smul_eq_mul,zero_mul] using G.smul (fun _:ℝ=>(0:ℝ))
  mean:=by
    intro t;by_cases h:a<b
    · rw [clipBrownRead_lt F h];exact brownianPulse_centered F h t
    · rw [clipBrownRead_not_lt F h];simp
  covar:=by
    intro s t;by_cases h:a<b
    · rw [clipBrownRead_lt F h];exact (brownianWindow F ap h).covar s t
    · rw [clipBrownRead_not_lt F h]
      have eq:a=b:=le_antisymm ab (le_of_not_gt h)
      simp [windowKernel,eq,covariance]

def cutDyad (q b:ℝ)(i:ℕ):ℝ:=min b (liteStart q i)
theorem cutDyad_zero {q b:ℝ}(le:q≤b):cutDyad q b 0=q:=by simp [cutDyad,liteStart,le]
theorem cutDyad_pos {q b:ℝ}(q0:0<q)(b0:0<b)(i:ℕ):0<cutDyad q b i:=lt_min b0 (litePos q0 i)
theorem cutDyad_next {q b:ℝ}(q0:0<q)(i:ℕ):cutDyad q b i≤cutDyad q b (i+1):=by
  apply min_le_min_left;rw [liteNext];linarith only [litePos q0 i]
def clippedDyadWindow (F:FBM.{0} (1/2)){q b:ℝ}(q0:0<q)(b0:0<b)(i:ℕ):
    PathLaw (windowKernel (cutDyad q b i) (cutDyad q b (i+1))):=
  clipBrownWindow F (cutDyad_pos q0 b0 i) (cutDyad_next q0 i)

theorem clipped_slab_profile (F:FBM (1/2)){a b:ℝ}(ap:0<a)(ab:a<b)(cap:b≤a+a)(t:ℝ)(w:F.Ω):
    |brownianPulse F ab.le t w|≤sqrt 2*liteHeight F a w*blockProfile (log a) t:=by
  rw [brownianPulse_physical F ab]
  have B:|primitiveOutput a b t (fun y=>F.B (y-a) w)|≤pulse t a*‖F.block a w‖:=by
    apply primitiveOutput_le ab.le t _ ((F.paths w).comp (continuous_id.sub continuous_const))
    intro y hy
    have H:|F.block a w (rescale a (y-a))|≤‖F.block a w‖:=(F.block a w).norm_coe_le_norm _
    rw [F.block_rescale ap (sub_nonneg.mpr hy.1) (by linarith only [cap,hy.2])] at H
    exact H
  have G:=mul_le_mul_of_nonneg_right (normalized_pulse_bound ap t) (liteHeightNonneg F a w)
  have E:sqrt a*liteHeight F a w=‖F.block a w‖:=by unfold liteHeight;field_simp
  calc _ ≤ _ :=B
       _ = (pulse t a*sqrt a)*liteHeight F a w:=by rw [mul_assoc,E]
       _ ≤ _ :=by simpa only [mul_right_comm _ (blockProfile _ _)] using G

theorem clipped_dyad_profile (F:FBM.{0} (1/2)){q b:ℝ}(q0:0<q)(b0:0<b)(i:ℕ)(w:F.Ω)(t:ℝ):
    |(clippedDyadWindow F q0 b0 i).X t w|≤liteWeightedHeight (q:=q) F i w*
        exp (-(1/2:ℝ)*|t-log (liteStart q i)|):=by
  change |clipBrownRead F (cutDyad q b i) (cutDyad q b (i+1)) t w|≤_
  by_cases h:cutDyad q b i<cutDyad q b (i+1)
  · have old:liteStart q i≤b:=by
      by_contra! no
      have hh:cutDyad q b i=b:=min_eq_left no.le
      have he:cutDyad q b (i+1)≤b:=min_le_left _ _
      linarith only [hh,h,he]
    have eq:cutDyad q b i=liteStart q i:=min_eq_right old
    have hu:cutDyad q b (i+1)≤liteStart q i+liteStart q i:=(min_le_right _ _).trans_eq (liteNext q i)
    simp only [eq] at h ⊢
    rw [clipBrownRead_lt F h]
    exact (clipped_slab_profile F (litePos q0 i) h hu t w).trans
      (mul_le_mul_of_nonneg_left (profile_half _ _) (mul_nonneg (sqrt_nonneg _) (liteHeightNonneg _ _ _)))
  · rw [clipBrownRead_not_lt F h];simp only [abs_zero]
    exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (liteHeightNonneg _ _ _)) (exp_pos _).le
#print axioms clipBrownWindow
#print axioms clipped_dyad_profile
end KiwiLean.R033

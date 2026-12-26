import KiwiLean.R007.ActualSideTarget
import KiwiLean.R007.EarlyWingCoupling
/-! Critical unequal Durfee sides change the mean count of their extra
geometric cells.  The uncentered drift includes the side difference
itself and is twice, not once, the difference between side offsets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped Topology

def cellCount (x:ℝ):ℝ:=exp (-x)/(1-exp (-x))

theorem cellCount_at_modal : cellCount b=1:=by
  simp only [cellCount,exp_neg,show exp b=2 by exact exp_log (by norm_num)]
  norm_num

theorem cellCount_continuous : ContinuousAt cellCount b:=by
  apply (continuous_exp.continuousAt.comp (x:=b) continuousAt_id.neg).div
    (continuousAt_const.sub (continuous_exp.continuousAt.comp (x:=b) continuousAt_id.neg))
  change 1-exp (-b)≠0
  rw [exp_neg,show exp b=2 by exact exp_log (by norm_num)]
  norm_num

theorem cellCount_true (M:ℝ)(mp:0<M)(i:ℕ):
    geoMean (geomSuccess (boltzTilt M mp) i)=cellCount (((i:ℝ)+1)/M):=by
  rw [boltzmann_success_as_exp M mp i]
  simp only [geoMean,expSuccess,cellCount,sub_sub_cancel]

/-- Side square contribution to a slope plus the genuine non-centered
count on one Gibbs wing. We only use differences, so the dense
early counts cancel exactly. -/
def sideCount (q:Tilt)(d:ℕ):ℝ:=(d:ℝ)+∑i∈range d,geoMean (geomSuccess q i)

theorem sideCount_step (M:ℝ)(mp:0<M)(i:ℕ):
    (sideCount (boltzTilt M mp) (i+1)-2*((i+1:ℕ):ℝ))-
    (sideCount (boltzTilt M mp) i-2*(i:ℝ))=cellCount (((i:ℝ)+1)/M)-1:=by
  unfold sideCount;rw [sum_range_succ,cellCount_true];push_cast;ring

theorem sideCount_window {M η r:ℝ}(mp:0<M)(q:ℝ→Prop)
    (modulus:∀x,q x→|cellCount x-1|≤η)(interval:∀x,|x-b|<r→q x)
    (d e:ℕ)(d0:|(d:ℝ)/M-b|<r)(e0:|(e:ℝ)/M-b|<r):
    |(sideCount (boltzTilt M mp) d-2*(d:ℝ))-(sideCount (boltzTilt M mp) e-2*(e:ℝ))|≤
    |(d:ℝ)-(e:ℝ)| *η:=by
  let g:=fun i:ℕ=>sideCount (boltzTilt M mp) i-2*(i:ℝ)
  have bound (a c:ℕ)(ac:a≤c)(h₁:|(a:ℝ)/M-b|<r)(h₂:|(c:ℝ)/M-b|<r):
      |g c-g a|≤((c:ℝ)-(a:ℝ))*η:=by
    have H:=walk_bound g a (c-a) η (by
      intro j hj
      rw [show g (a+j+1)-g (a+j)=_ from sideCount_step M mp (a+j)]
      apply modulus _ (interval _ ?_)
      have A:(a:ℝ)≤((a+j:ℕ):ℝ)+1:=by push_cast;linarith only[Nat.cast_nonneg (α:=ℝ) j]
      have B:((a+j:ℕ):ℝ)+1≤(c:ℝ):=by exact_mod_cast (show a+j+1≤c by omega)
      have V:=div_le_div_of_nonneg_right A mp.le
      have W:=div_le_div_of_nonneg_right B mp.le
      rw [abs_lt] at h₁ h₂ ⊢
      exact ⟨by linarith only [V,h₁.1],by linarith only [W,h₂.2]⟩)
    rw [Nat.add_sub_of_le ac,Nat.cast_sub ac] at H;exact H
  rcases le_total d e with h|h
  · have H:=bound d e h d0 e0
    rw [abs_sub_comm] at H
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h : (d:ℝ)≤(e:ℝ))),neg_sub];exact H
  · have H:=bound e d h e0 d0
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (e:ℝ)≤(d:ℝ)))];exact H

theorem unequal_side_count_drift (M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (d e:ℕ→ℕ){u v:ℝ}(U:Tendsto (fun n=>loc (M n) (d n)) atTop (𝓝 u))
    (V:Tendsto (fun n=>loc (M n) (e n)) atTop (𝓝 v)):
    Tendsto (fun n=>(sideCount (boltzTilt (M n) (P n)) (d n)-
      sideCount (boltzTilt (M n) (P n)) (e n))/sqrt (M n)) atTop (𝓝 (2*(u-v))):=by
  have H:Tendsto (fun n=>((d n:ℝ)-(e n:ℝ))/sqrt (M n)) atTop (𝓝 (u-v)):=by
    exact (U.sub V).congr (fun n=>by dsimp only[loc];ring)
  let B:=|u-v|+1
  have bp:0<B:=by dsimp[B];positivity
  have C:=H.abs.eventually (Iio_mem_nhds (show |u-v|<B by dsimp[B];linarith))
  have D:=macroscopic_side_of_loc M P large d U
  have E:=macroscopic_side_of_loc M P large e V
  let g:=fun n i=>sideCount (boltzTilt (M n) (P n)) i-2*(i:ℝ)
  have err:Tendsto (fun n=>(g n (d n)-g n (e n))/sqrt (M n)) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr;intro ε ep
    let η:=ε/(2*B)
    have ηp:0<η:=div_pos ep (mul_pos (by norm_num) bp)
    obtain ⟨r,rp,modulus⟩:=Metric.continuousAt_iff.mp cellCount_continuous η ηp
    filter_upwards [Metric.tendsto_nhds.mp D r rp,Metric.tendsto_nhds.mp E r rp,C] with n dn en cn
    rw [Real.dist_eq] at dn en
    have K:=sideCount_window (P n) (fun x=>|x-b|<r) (fun x hx=>by
      have h:=modulus (by simpa only [Real.dist_eq] using hx)
      simpa only [Real.dist_eq,cellCount_at_modal] using h.le) (fun _ hx=>hx) (d n) (e n) dn en
    have s:=sqrt_pos.mpr (P n)
    change |((d n:ℝ)-(e n:ℝ))/sqrt (M n)|<B at cn
    rw [abs_div,abs_of_pos s] at cn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos s]
    change |g n (d n)-g n (e n)|/sqrt (M n)<ε
    calc _≤(|(d n:ℝ)-(e n:ℝ)| *η)/sqrt (M n):=div_le_div_of_nonneg_right K s.le
         _=(|(d n:ℝ)-(e n:ℝ)|/sqrt (M n))*η:=by ring
         _<B*η:=mul_lt_mul_of_pos_right cn ηp
         _<ε:=by dsimp[η];field_simp [bp.ne'];linarith
  have L:=err.add (H.const_mul 2)
  rw [zero_add] at L
  exact L.congr (fun n=>by dsimp only[g];ring)

#print axioms unequal_side_count_drift
end KiwiLean.R007.SideCLT

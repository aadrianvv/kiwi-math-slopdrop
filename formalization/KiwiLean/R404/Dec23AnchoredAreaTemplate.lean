import KiwiLean.R404.Dec23VolumeUnitRebase
import KiwiLean.R404.Dec23VolumeTemplate
/-! An all-cardinalities uniform bound for the anchored continuum tent,
with no empirical count, CDF continuity, tail prior, or measurable choice
of large clusters. At zero and at infinity the true root template vanishes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory
open scoped ENNReal Topology

def referenceAreaTemplate (m:ℕ)(c v:ℝ)(ω:Config):ℝ:=
  volumeTent ((c*((clusterVolume ω).toNat:ℝ)/(m:ℝ)-1)/v)

theorem tent_dilation_error {v u t δ:ℝ}(vp:0<v)(u0:0≤u)(δ0:0≤δ)(st:1≤t)(close:t≤1+δ):
    |volumeTent ((t*u-1)/v)-volumeTent ((u-1)/v)|≤((1+2*v)/v)*δ:=by
  have above:u≤t*u:=le_mul_of_one_le_left u0 st
  by_cases off:1+2*v≤u
  · have l:2≤(u-1)/v:=(le_div_iff₀ vp).mpr (by linarith only [off])
    have h:2≤(t*u-1)/v:=(le_div_iff₀ vp).mpr (by linarith only [off,above])
    rw [volumeTent_zero (Or.inr h),volumeTent_zero (Or.inr l),sub_self,abs_zero]
    positivity
  apply (volumeTent_lipschitz _ _).trans
  rw [←sub_div,abs_div,abs_of_pos vp,show (t*u-1)-(u-1)=(t-1)*u by ring,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr st) u0)]
  have price: (t-1)*u≤δ*(1+2*v):=mul_le_mul (by linarith only [close]) (le_of_not_ge off) u0 δ0
  exact (div_le_div_of_nonneg_right price vp.le).trans_eq (by ring)

theorem anchor_template_uniform {c v:ℝ}{n:ℕ}(cp:0<c)(vp:0<v)(np:0<n)(size:0<anchorVolume c n)(ω:Config):
    |referenceAreaTemplate (anchorVolume c n) c v ω-areaTemplate n v ω|≤((1+2*v)/v)*(1/(anchorVolume c n:ℝ)):=by
  let m:ℝ:=anchorVolume c n
  let k:ℝ:=(clusterVolume ω).toNat
  have kp:0≤k:=Nat.cast_nonneg _
  have nr:0<(n:ℝ):=Nat.cast_pos.mpr np
  have mr:0<m:=Nat.cast_pos.mpr size
  have lo:m≤(n:ℝ)*c:=Nat.floor_le (mul_nonneg nr.le cp.le)
  have hi:(n:ℝ)*c<m+1:=Nat.lt_floor_add_one _
  have top:(n:ℝ)*c/m≤1+1/m:=by
    apply (div_le_iff₀ mr).mpr
    calc _≤m+1:=hi.le
         _= _:=by field_simp [mr.ne']
  have H:=tent_dilation_error vp (div_nonneg kp nr.le) (one_div_nonneg.mpr mr.le)
    ((one_le_div mr).mpr lo) top
  change |volumeTent ((c*k/m-1)/v)-volumeTent ((k/(n:ℝ)-1)/v)|≤_
  have eq:((n:ℝ)*c/m)*(k/(n:ℝ))=c*k/m:=by field_simp [mr.ne',nr.ne']
  rwa [eq] at H

theorem anchor_template_integral {c v:ℝ}{n:ℕ}(cp:0<c)(vp:0<v)(np:0<n)(size:0<anchorVolume c n)(p:Icc (0:ℝ) 1):
    |(∫ω,referenceAreaTemplate (anchorVolume c n) c v ω ∂siteLaw p)-(∫ω,areaTemplate n v ω ∂siteLaw p)|≤
      ((1+2*v)/v)*(1/(anchorVolume c n:ℝ)):=by
  let m:=anchorVolume c n
  have I:Integrable (referenceAreaTemplate m c v) (siteLaw p):=integrable_volume_tent_of_cardinal p (fun y:ℕ∞=>(c*(y.toNat:ℝ)/(m:ℝ)-1)/v)
  have J:Integrable (areaTemplate n v) (siteLaw p):=integrable_volume_tent_of_cardinal p (fun y:ℕ∞=>((y.toNat:ℝ)/(n:ℝ)-1)/v)
  rw [←integral_sub I J]
  calc _≤∫ω,|referenceAreaTemplate m c v ω-areaTemplate n v ω| ∂siteLaw p:=abs_integral_le_integral_abs
       _≤∫_ω:Config,((1+2*v)/v)*(1/(m:ℝ)) ∂siteLaw p:=
           integral_mono (I.sub J).abs (integrable_const _) (anchor_template_uniform cp vp np size)
       _= _:=by simp [m]

#print axioms tent_dilation_error
#print axioms anchor_template_integral
end KiwiLean.R404.Triangular.RecordCross
end

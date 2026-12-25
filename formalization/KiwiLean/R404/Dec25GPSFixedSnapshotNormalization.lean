import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The exact fixed-negative GPS snapshot can be used without calibrating
the raw limiting tilt to −1. A strictly positive *square* four-arm
amplitude is retained as a separate, explicit input. No comparison to
a round arm probability is silently assumed. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace KiwiLean.R404.GPSFixedSnapshot

def meshRadius (n:ℕ):ℝ := (n:ℝ)+1

def snapshotRate (arm:ℕ→ℝ)(n:ℕ):ℝ :=
  (meshRadius n)^(-(2:ℝ))/arm n

def minusOneBias (arm:ℕ→ℝ)(n:ℕ):ℝ :=
  exp (-snapshotRate arm n)/2

lemma meshRadius_pos (n:ℕ):0<meshRadius n:=by unfold meshRadius;positivity

theorem fixed_negative_raw_limit {arm:ℕ→ℝ}{c:ℝ}(ap:∀n,0<arm n)(cp:0<c)
    (amplitude:Tendsto (fun n=>arm n*(meshRadius n)^(5/4:ℝ)) atTop (𝓝 c)):
    Tendsto (fun n=>(minusOneBias arm n-1/2)*(meshRadius n)^(3/4:ℝ))
      atTop (𝓝 (-(1/(2*c)))) :=by
  let R:=meshRadius
  let A:=fun n=>arm n*(R n)^(5/4:ℝ)
  let r:=snapshotRate arm
  have rpos(n:ℕ):0<r n:=by
    have hp:=meshRadius_pos n
    have ha:=ap n
    dsimp [r,snapshotRate];positivity
  have Rtop:Tendsto R atTop atTop:=
    tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have mesh:Tendsto (fun n=>R n^(-(3/4:ℝ))) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num:0<(3/4:ℝ))).comp Rtop
  have rateIdentity(n:ℕ):r n=(R n)^(-(3/4:ℝ))/A n:=by
    have hR:0<R n:=meshRadius_pos n
    have powEq:(R n)^(-(3/4:ℝ))/(R n)^(5/4:ℝ)=(R n)^(-(2:ℝ)):=by
      rw [←Real.rpow_sub hR]
      congr 1;norm_num
    dsimp only [r,snapshotRate,A]
    change (R n)^(-(2:ℝ))/arm n = (R n)^(-(3/4:ℝ))/(arm n*(R n)^(5/4:ℝ))
    rw [←powEq]
    field_simp [(ap n).ne', (Real.rpow_pos_of_pos hR (5/4:ℝ)).ne']
  have rate0:Tendsto r atTop (𝓝 0):=by
    have L:=mesh.div amplitude cp.ne'
    simpa only [zero_div] using L.congr (fun n=> (rateIdentity n).symm)
  let g:ℝ→ℝ:=fun x=>1-exp (-x)
  have D:HasDerivAt g 1 0:=by
    convert (((hasDerivAt_id (0:ℝ)).const_mul (-1:ℝ)).exp.const_sub 1) using 1 <;> simp [g]
  have sub:Tendsto r atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨rate0,Eventually.of_forall (fun n=>(rpos n).ne')⟩
  have X:Tendsto (fun n=>(1-exp (-(r n)))/r n) atTop (𝓝 1):=by
    simpa [g,div_eq_inv_mul,Function.comp_def] using D.tendsto_slope_zero.comp sub
  have C:Tendsto (fun n=> -(1/(2*A n))) atTop (𝓝 (-(1/(2*c)))) :=
    (tendsto_const_nhds.div (amplitude.const_mul 2) (by positivity:2*c≠0)).neg
  have Y:=X.mul C
  rw [one_mul] at Y
  apply Y.congr
  intro n
  have hR:0<R n:=meshRadius_pos n
  have Ap:0<A n:=by
    have ha:=ap n
    dsimp [A];positivity
  have H:r n*(R n)^(3/4:ℝ)=1/A n:=by
    rw [rateIdentity,div_mul_eq_mul_div,←Real.rpow_add hR]
    have zero:-(3/4:ℝ)+3/4=0:=by norm_num
    rw [zero,Real.rpow_zero]
  dsimp only [minusOneBias]
  change ((1-exp (-(r n)))/r n)*(-(1/(2*A n)))=
    (exp (-(r n))/2-1/2)*(R n)^(3/4:ℝ)
  have H' : -(1/(2*A n))= -(r n*(R n)^(3/4:ℝ))/2 := by
    rw [H]
    field_simp [Ap.ne']
  rw [H']
  field_simp [(rpos n).ne']
  ring

#print axioms fixed_negative_raw_limit
end KiwiLean.R404.GPSFixedSnapshot

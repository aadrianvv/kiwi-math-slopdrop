import KiwiLean.R007.ExactQuarterGridPrice
import KiwiLean.R007.ExactCofinalMeshWindow
import Mathlib.Analysis.Complex.ExponentialBounds
import KiwiLean.R007.ExactCofinalPriceCoordinates
/-! For every requested relative price precision, a single finite
strict-margin mesh lower-bounds the full late two-cut target, with
BOTH true lattice atoms retained in the mesh error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
theorem quarter_margin_general {M γ:ℝ}(big:32≤M)(gg:1/M≤γ)(G:ℕ)(gp:0<G)
    (fine:(SideCLT.b-1/4)/(G:ℝ)≤γ)(L w v n:ℕ)(lq:L=quarterSide M)
    (ld:M/2≤((L+w:ℕ):ℝ))(hd:((L+w:ℕ):ℝ)≤M)(le:M/2≤((L+v:ℕ):ℝ))(he:((L+v:ℕ):ℝ)≤M)
    (close:|((min (L+w) (L+v):ℕ):ℝ)/M-SideCLT.b|≤γ)(lp:0<L)(x y:ArrayPair L)
    (drift:3*γ*|sideOffset (boltzTilt M (by linarith)) L w v/sqrt M|≤3/4):
    let q:=boltzTilt M (by linarith);let μ:=(tailPairLaw q L w).prod (tailPairLaw q L v)
    let S:=(@lateFiber L w n x)×ˢ(@lateFiber L v n y)
    (M*sqrt M)^2*μ.real (S∩{z|twoTrueGrid M q lp x y z.1 z.2 (uniformKnot (1/4) SideCLT.b G) 1})≤
        (M*sqrt M)^2*μ.real (late5Event n L (earlyFive lp x y))+γ*quarterError:=by
  subst L;exact quarter_margin_price big gg G gp fine w v n ld hd le he close lp x y drift
theorem cofinal_mesh_residual {size:ℕ→ℕ}(S:SharedIncoming (1/4) size)(sc:Tendsto size atTop atTop)
    (cut:∀k,S.L k=quarterSide (temperature (size k))) {c:ℝ}(cp:0<c):
    ∃G:ℕ,0<G ∧ ∀ᶠ k in atTop,meshCash S G k≤completeLatePrice (w:=S.w k) (v:=S.v k) (size k) (S.lp k) (S.x k) (S.y k)+c/4:=by
  let M:=fun k=>temperature (size k)
  have mp(k):0<M k:=temperature_pos _
  have lt0:Tendsto M atTop atTop:=temperature_large.comp sc
  let d:=fun k=>S.L k+S.w k;let e:=fun k=>S.L k+S.v k
  let u:=fun k=>sideOffset (originalTilt (size k)) (S.L k) (S.w k) (S.v k)/sqrt (M k)
  have dconv:=macroscopic_side_of_loc M mp lt0 d S.sx
  have econv:=macroscopic_side_of_loc M mp lt0 e S.sy
  have U:Tendsto u atTop (𝓝 (2*(S.u-S.z))):=unequal_side_count_drift M mp lt0 d e S.sx S.sy
  have bl:1/2<b:=by unfold b;linarith only[log_two_gt_d9]
  have br:b<1:=by unfold b;linarith only[log_two_lt_d9]
  obtain ⟨γ,G,gp,fine,bill,win⟩:=cofinal_mesh_window (B:=quarterError) cp bl br M u mp lt0 d e dconv econv U
  refine ⟨G,gp,?_⟩
  filter_upwards [win] with k win
  obtain ⟨big,gg,wd,we,near,hu⟩:=win
  have fin:=quarter_margin_general big gg G gp fine _ _ _ (size k) (cut k) wd.1 wd.2 we.1 we.2 near
     (S.lp k) (S.x k) (S.y k) hu
  change _≤completeLatePrice (w:=S.w k) (v:=S.v k) (size k) (S.lp k) (S.x k) (S.y k)+γ*quarterError at fin
  exact fin.trans (add_le_add le_rfl bill)
#print axioms cofinal_mesh_residual

end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming


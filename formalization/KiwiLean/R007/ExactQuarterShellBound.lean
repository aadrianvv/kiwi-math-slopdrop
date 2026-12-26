import KiwiLean.R007.ExactScaledPairedShell
import KiwiLean.R007.ExactQuarterSplitGeometry
/-! Genuine ordinary TWO-shape, TWO-size price on the full saddle
band. The same fourth of the temperature is used for every side,
not a random split depending on the early arrays. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def centralPairFee (A:ℝ)(k:ℕ):ℝ:=
  (reserveConstant 1/((1/32)*sqrt (1/32)))^2*(1+8*exp (Temperature.macroVarianceCap (1/4)*(1/4:ℝ)^2/8))*
   (A*3^k)^2*(expShellConstant (k*2) ((1/4:ℝ)/2)).toReal
theorem quarter_split_true_side_upper {M s A:ℝ}(big:32≤M)(sp:0<s)(an:0≤A)(k n d e:ℕ)
    (lo:M/2≤(d:ℝ))(hi:(d:ℝ)≤M)(lo':M/2≤(e:ℝ))(hi':(e:ℝ)≤M)
    (low:∀(mp:0<M)(lp:0<quarterSide M),scaledLowUpper (boltzTilt M mp) lp M s A k):
    let q:=boltzTilt M (by linarith)
    let o:=|(SideCLT.sideCount q d-SideCLT.sideCount q e)/sqrt M|
    s^2*(M*sqrt M)^2*(sidePairPrice q d e n).toReal≤centralPairFee A k*(1+o)^(k*2):=by
  intro q o
  let L:=quarterSide M;let N:=reserveSixteenth M;let w:=lateRemainder M d;let v:=lateRemainder M e
  have mp:0<M:=by linarith
  obtain ⟨lp,np,lc,_,nr,bn,ed,wd⟩:=quarter_split_geometry big d lo hi
  obtain ⟨_,_,_,_,_,_,ee,we⟩:=quarter_split_geometry big e lo' hi'
  have one:1≤M:=by linarith
  have H:=scaled_true_two_area_shell (M:=M) (a:=1/4) (B:=1) (h:=1/32) one (by norm_num) (by norm_num)
    1 1 L N N w v n lp np np (by linarith only[lc])
    (by simpa only [one_mul] using bn) (by simpa only[one_mul] using bn)
    (by linarith only[nr]) (by linarith only[nr])
    (by simpa only[one_mul] using wd) (by simpa only[one_mul] using we)
    sp an k (low mp lp)
  have D:|sideOffset q L (2*N+w) (2*N+v)|/sqrt M=o:=by
    change |SideCLT.sideCount q (quarterSide M+(2*reserveSixteenth M+lateRemainder M d))-
      SideCLT.sideCount q (quarterSide M+(2*reserveSixteenth M+lateRemainder M e))|/sqrt M=o
    rw[ed,ee];dsimp only[o];rw[abs_div,abs_of_nonneg (sqrt_nonneg M)]
  change s^2*(M*sqrt M)^2*(sidePairPrice q (L+(2*N+w)) (L+(2*N+v)) n).toReal≤_ at H
  rw [show L+(2*N+w)=d from ed,show L+(2*N+v)=e from ee] at H
  apply H.trans_eq
  rw [D];unfold centralPairFee;ring

theorem two_location_polynomial {x y o:ℝ}(H:o≤3*|x-y|)(nn:0≤o)(k:ℕ):
    (1+o)^k≤(3:ℝ)^k*(1+|x|)^k*(1+|y|)^k:=by
  have h:1+o≤3*(1+|x|)*(1+|y|):=by
    have D:|x-y|≤|x|+|y|:=by simpa only[sub_zero,zero_sub,abs_neg] using abs_sub_le x 0 y
    nlinarith only[H,D,abs_nonneg x,abs_nonneg y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  simpa only[mul_pow] using pow_le_pow_left₀ (by positivity:0≤1+o) h k
#print axioms quarter_split_true_side_upper
end KiwiLean.R007.BlockFourier.MacroBridge

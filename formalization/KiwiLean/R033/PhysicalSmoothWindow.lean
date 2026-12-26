import KiwiLean.R033.SmoothSumGram
import KiwiLean.R033.PulseSmoothLoad
import KiwiLean.R033.RightReferenceDefs
/-! An arbitrary smooth observation of the true cutoff noise [2,H+2],
on the same finite collection of original Brownian samples. The covariance
is ONE exact continuum integral, also for the last cropped dyadic cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory

def dyadOld (H:ℕ)(i:Fin (prefixCover H)):ℝ:=actualStart i.val
def dyadNew (H:ℕ)(i:Fin (prefixCover H)):ℝ:=min ((H:ℝ)+2) (2*actualStart i.val)
theorem dyadOld_lt (H:ℕ)(i:Fin (prefixCover H)):dyadOld H i<dyadNew H i:=
  lt_min (actualStart_cover_lt i.isLt) (by change actualStart i.val<2*actualStart i.val;linarith only [actualStart_pos i.val])

def smoothActualRead {Y:Type*}(F:FBM (1/2))(H:ℕ)(e:ℕ→Y→F.Ω)(g:SmoothWeight):Y→ℝ:=
  smoothWorldRead F (fun i:Fin (prefixCover H)=>e i.val) (dyadOld H) (dyadNew H) (dyadOld_lt H) (fun _=>g)

theorem physical_gram_join (H:ℕ)(f:ℝ→ℝ)(c:Continuous f):
    (∑i:Fin (prefixCover H),∫y in dyadOld H i..dyadNew H i,f y)=∫y in 2..((H:ℝ)+2),f y:=by
  let R:ℝ:=(H:ℝ)+2
  let a:=cutDyad 2 R
  have E(i:Fin (prefixCover H)): a i.val=dyadOld H i:=min_eq_right (actualStart_cover_lt i.isLt).le
  have E'(i:Fin (prefixCover H)):a (i.val+1)=dyadNew H i:=by unfold a cutDyad dyadNew;rw [liteNext];congr 1;change actualStart i.val+actualStart i.val=2*actualStart i.val;ring
  have sum: (∑i:Fin (prefixCover H),∫y in dyadOld H i..dyadNew H i,f y)=
        ∑i∈range (prefixCover H),∫y in a i..a (i+1),f y:=by
    simp_rw [←E,←E'];exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>∫y in a j..a (j+1),f y) (prefixCover H)
  rw [sum, intervalIntegral.sum_integral_adjacent_intervals (fun i _=>c.intervalIntegrable (a i) (a (i+1)))]
  exact congrArg₂ (fun x y:ℝ=>∫t in x..y,f t)
    (cutDyad_zero (show (2:ℝ)≤R by dsimp only [R];linarith only [Nat.cast_nonneg (α:=ℝ) H])) (clip_endpoint_exact H)

theorem smooth_actual_gram {Y:Type*}[MeasurableSpace Y](F:FBM (1/2))(W:Measure Y)[IsProbabilityMeasure W]
    (H:ℕ)(e:ℕ→Y→F.Ω)(ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W F.μ)(g h:SmoothWeight):
    cov[smoothActualRead F H e g,smoothActualRead F H e h;W]=∫y in 2..((H:ℝ)+2),h.w y*g.w y:=by
  have hg:Continuous g.w:=continuous_iff_continuousAt.mpr fun y=>(g.fd y).continuousAt
  have hh:Continuous h.w:=continuous_iff_continuousAt.mpr fun y=>(h.fd y).continuousAt
  exact (smooth_world_gram F W _ (ind.precomp (g:=fun i:Fin (prefixCover H)=>i.val) Fin.val_injective)
    (fun i=>law i.val) _ _ (dyadOld_lt H) (fun _=>g) (fun _=>h)).trans (physical_gram_join H _ (hh.mul hg))

theorem smooth_actual_gaussian {Y:Type*}[MeasurableSpace Y](F:FBM (1/2))(W:Measure Y)[IsProbabilityMeasure W]
    (H:ℕ)(e:ℕ→Y→F.Ω)(ind:iIndepFun e W)(law:∀i,MeasurePreserving (e i) W F.μ):
    IsGaussianProcess (smoothActualRead F H e) W:=
  (smooth_world_gaussian F W _ (ind.precomp (g:=fun i:Fin (prefixCover H)=>i.val) Fin.val_injective)
    (fun i=>law i.val) _ _ (dyadOld_lt H)).comp_right (fun g:SmoothWeight=>fun _=>g)

theorem smooth_actual_right {Y:Type*}(F:FBM (1/2))(H:ℕ)(e:ℕ→Y→F.Ω)(rev:Bool)(w J:ℝ)(z:Y):
    smoothActualRead F H e (rightLoad rev w ((H:ℝ)+2) J) z=
       ∑i∈range (prefixCover H),rightBrown F (e i z) rev w ((H:ℝ)+2) J (actualStart i) (min ((H:ℝ)+2) (2*actualStart i)):=by
  unfold smoothActualRead smoothWorldRead
  simp_rw [rightLoad_read F (dyadOld_lt H _)]
  exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>rightBrown F (e j z) rev w ((H:ℝ)+2) J (actualStart j) (min ((H:ℝ)+2) (2*actualStart j))) (prefixCover H)

theorem smooth_actual_pulse {Y:Type*}(F:FBM (1/2))(H:ℕ)(e:ℕ→Y→F.Ω)(t:ℝ)(z:Y):
    smoothActualRead F H e (pulseLoad t) z=
       ∑i∈range (prefixCover H),ordinaryRefPulse F i ((H:ℝ)+2) (e i z) t:=by
  rw [←Fin.sum_univ_eq_sum_range]
  unfold smoothActualRead smoothWorldRead
  apply Finset.sum_congr rfl
  intro i _
  have E:actualStart i.val+2*((2^i.val:ℕ):ℝ)=2*actualStart i.val:=by
    simp only [actualStart,Nat.cast_pow,Nat.cast_ofNat];ring
  rw [ordinaryRefPulse,E]
  change smoothBrown F _ (pulseLoad t) (e i.val z)=clipBrownRead F (dyadOld H i) (dyadNew H i) t (e i.val z)
  rw [clipBrownRead_lt F (dyadOld_lt H i)]
  exact congrFun (pulseLoad_read F (dyadOld_lt H i) t) (e i.val z)

#print axioms smooth_actual_gram
#print axioms smooth_actual_right
#print axioms smooth_actual_pulse
end KiwiLean.R033

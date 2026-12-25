import KiwiLean.R033.ClippedChainRead
import KiwiLean.R033.PrefixCutGeometry
/-! Full physical finite-window chain at the exact polynomial cutoff.
A zero-length residual contributes identically zero, whatever Brownian
samples are put there. No zero atomic coefficient is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def ordinaryRefPulse (F:FBM (1/2))(i:ℕ)(R:ℝ)(w:F.Ω)(t:ℝ):ℝ:=
  clipBrownRead F (actualStart i) (min R (actualStart i+2*((2^i:ℕ):ℝ))) t w

theorem clip_endpoint_exact (H:ℕ):cutDyad 2 ((H:ℝ)+2) (prefixCover H)=(H:ℝ)+2:=by
  apply min_eq_left
  change _≤actualStart (prefixCover H)
  rw [actualStart_eq]
  exact add_le_add (by exact_mod_cast prefixCover_large H) le_rfl

def zeroResidual (F:FBM.{0} (1/2))(H:ℕ):PathLaw (windowKernel (cutDyad 2 ((H:ℝ)+2) (prefixCover H)) ((H:ℝ)+2)):=
  clipBrownWindow F (cutDyad_pos (by norm_num) (by positivity) _) (min_le_left _ _)

theorem zeroResidual_read (F:FBM.{0} (1/2))(H:ℕ)(w:F.Ω)(t:ℝ):(zeroResidual F H).X t w=0:=by
  change clipBrownRead F _ _ t w=0
  rw [clip_endpoint_exact,clipBrownRead_not_lt F (lt_irrefl _)]

theorem clipped_refPulse (F:FBM.{0} (1/2)){H i:ℕ}(hi:i<prefixCover H)(w:F.Ω)(t:ℝ):
    (clippedDyadWindow F (by norm_num:(0:ℝ)<2) (by positivity:0<(H:ℝ)+2) i).X t w=
      ordinaryRefPulse F i ((H:ℝ)+2) w t:=by
  change clipBrownRead F (cutDyad 2 ((H:ℝ)+2) i) (cutDyad 2 ((H:ℝ)+2) (i+1)) t w=_
  have h:cutDyad 2 ((H:ℝ)+2) i=actualStart i:=min_eq_right (actualStart_cover_lt hi).le
  have e:liteStart 2 (i+1)=actualStart i+2*((2^i:ℕ):ℝ):=by simp only [liteStart,actualStart,Nat.cast_pow,Nat.cast_ofNat,pow_succ];ring
  dsimp only [ordinaryRefPulse]
  rw [h,cutDyad,e]

theorem physical_clipped_reference (F:FBM.{0} (1/2))(H:ℕ)(w:ℕ→F.Ω)(u:F.Ω)(t:ℝ):
    clippedChainRead F (by norm_num:(0:ℝ)<2) (by positivity:0<(H:ℝ)+2) (prefixCover H) (zeroResidual F H) (fun i=>w i.val) u t=
      ∑i∈range (prefixCover H),ordinaryRefPulse F i ((H:ℝ)+2) (w i) t:=by
  unfold clippedChainRead
  rw [zeroResidual_read,add_zero,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact clipped_refPulse F i.isLt _ _
#print axioms clip_endpoint_exact
#print axioms physical_clipped_reference
end KiwiLean.R033

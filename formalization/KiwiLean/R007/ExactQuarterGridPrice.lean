import KiwiLean.R007.ExactQuarterMeshCash
import KiwiLean.R007.ExactNormalizedGridBracket
/-! Genuine finite comparison in the central square, on original
arrays, between the complete exact-size event and a strict unit margin
on a chosen grid. The normalized price loss is linear in its width. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def quarterError :ℝ:=5*gridBill (1/4) 2 (1/8) 1 1 (1/32)
theorem quarter_margin_price {M γ:ℝ}(big:32≤M)(gg:1/M≤γ)(G:ℕ)(gp:0<G)
    (fine:(SideCLT.b-1/4)/(G:ℝ)≤γ)(w v n:ℕ)
    (ld:M/2≤((quarterSide M+w:ℕ):ℝ))(hd:((quarterSide M+w:ℕ):ℝ)≤M)
    (le:M/2≤((quarterSide M+v:ℕ):ℝ))(he:((quarterSide M+v:ℕ):ℝ)≤M)
    (close:|((min (quarterSide M+w) (quarterSide M+v):ℕ):ℝ)/M-SideCLT.b|≤γ)
    (lp:0<quarterSide M)(x y:ArrayPair (quarterSide M))
    (drift:3*γ*|sideOffset (boltzTilt M (by linarith)) (quarterSide M) w v/sqrt M|≤3/4):
    let q:=boltzTilt M (by linarith);let L:=quarterSide M;let μ:=(tailPairLaw q L w).prod (tailPairLaw q L v)
    let S:=(@lateFiber L w n x)×ˢ(@lateFiber L v n y)
    (M*sqrt M)^2*μ.real (S∩{z|twoTrueGrid M q lp x y z.1 z.2 (uniformKnot (1/4) SideCLT.b G) 1})≤
        (M*sqrt M)^2*μ.real (late5Event n L (earlyFive lp x y))+γ*quarterError:=by
  intro q L μ S
  let N:=reserveSixteenth M
  have mp:0<M:=by linarith
  obtain ⟨_,np,lc,_,nr,bn,du,dw⟩:=quarter_split_geometry big (quarterSide M+w) ld hd
  obtain ⟨_,_,_,_,_,_,ev,ew⟩:=quarter_split_geometry big (quarterSide M+v) le he
  let H:=min (quarterSide M+w) (quarterSide M+v)
  have lh:M/2≤(H:ℝ):=by simp only[H,Nat.cast_min,le_min_iff];exact ⟨ld,le⟩
  have hh:(H:ℝ)≤M:=by simp only [H,Nat.cast_min];exact (min_le_left ..).trans hd
  obtain ⟨J,m,jb,mb,rad,mesh⟩:=quarter_split_mesh big gg G gp fine H lh hh close
  have wfit:2*N≤w:=by dsimp only[N];omega
  have vfit:2*N≤v:=by dsimp only[N];omega
  obtain ⟨w',rfl⟩:=Nat.exists_eq_add_of_le wfit
  obtain ⟨v',rfl⟩:=Nat.exists_eq_add_of_le vfit
  have ga:0≤γ:=(one_div_nonneg.mpr mp.le).trans gg
  have fw:((2*N+w':ℕ):ℝ)≤2*M:=by push_cast at hd ⊢;linarith
  have fv:((2*N+v':ℕ):ℝ)≤2*M:=by push_cast at he ⊢;linarith
  let A:=sideOffset q L (2*N+w') (2*N+v')/sqrt M
  have neg:sideOffset q L (2*N+v') (2*N+w')/sqrt M= -A:=by dsimp [sideOffset,A];ring
  have bill:2*(1/8:ℝ)+quarterMeshRadius M γ G*|A|≤1:=by
    linarith only[drift,mul_le_mul_of_nonneg_right rad (abs_nonneg A)]
  have out:=normalized_true_grid_lower (a:=1/4) (ε:=1/8) (B:=2) (h:=1/32) (η:=5*γ)
    mp (by norm_num) (by norm_num) (by norm_num) (by positivity) 1 1 L N N w' v' n J m lp np np
    (by linarith only[lc]) (by simpa only[one_mul] using bn) (by simpa only[one_mul] using bn)
    (by linarith only[nr]) (by linarith only[nr]) mb jb fw fv x y _ mesh (by norm_num:0≤(1:ℝ)) bill (by
       change 2*(1/8:ℝ)+quarterMeshRadius M γ G*|sideOffset q L (2*N+v') (2*N+w')/sqrt M|≤1
       rw [neg,abs_neg];exact bill)
  exact out.trans_eq (by unfold quarterError;ring)
#print axioms quarter_margin_price
end KiwiLean.R007.BlockFourier.MacroBridge

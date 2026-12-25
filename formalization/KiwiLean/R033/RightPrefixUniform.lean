import KiwiLean.R033.RightOriginalRead
import KiwiLean.R033.PrefixCutGeometry
/-! Uniform approximation, jointly in w in every compact of [0,+∞), of
the original coefficient prefix by its actual coupled Brownian integrated
path. This is pathwise on every sample where both jump conventions match;
the recurrent bound is the same at frequency zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem rightAtom_cut (F:FBM (1/2)){n:ℕ}(z:SignBlock F n) (b rev:Bool)(w R J q r:ℝ):
    rightAtom F z b rev w R J q r=rightAtom F z b rev w R J q (min r (q+2*(n:ℝ))):=by
  unfold rightAtom
  apply Finset.sum_congr rfl
  intro j _
  have lt':signPosition n q j<q+2*(n:ℝ):=by
    rcases j with j|j
    · change q+2*(j.val:ℝ)<_;have h:((j.val+1:ℕ):ℝ)≤n:=by exact_mod_cast j.isLt
      push_cast at h;linarith
    · change q+2*(j.val:ℝ)+1<_;have h:((j.val+1:ℕ):ℝ)≤n:=by exact_mod_cast j.isLt
      push_cast at h;linarith
  simp only [lt_min_iff,lt',and_true]

theorem right_prefix_uniform (F:FBM (1/2))(z:DyadicWorld F)(good:∀i,fullPrimitiveMatch F (2^i) (z i))
    (H:ℕ){J U:ℝ}(cap:(H:ℝ)+2≤J)(sg rev:Bool){w:ℝ}(w0:0≤w)(wu:w≤U):
    let R:ℝ:=(H:ℝ)+2
    let N:=prefixCover H
    let s:ℝ:=if sg then -1 else 1
    |(∑j∈range H,rightWeight rev w R J ((j:ℝ)+2)*(s^j*ordinaryPhysicalStream F z j))-
        ∑i∈range N,rightBrown F (if sg then (z i).1.2 else (z i).1.1) rev w R J (actualStart i)
             (min R (2*actualStart i))|≤(1+U)*∑i∈range N,sqrt (actualStart i)*physicalMark F (2^i) (z i):=by
  dsimp only
  let R:ℝ:=(H:ℝ)+2
  have r0:0<R:=by dsimp only [R];positivity
  rw [right_original_prefix F z _ _ (prefixCover_large H) J w R sg rev,←sum_sub_distrib,mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i hi
  let q:=actualStart i
  have hl:q<R:=actualStart_cover_lt (Finset.mem_range.mp hi)
  have q0:0<q:=actualStart_pos i
  have qeq:q=2*((2^i:ℕ):ℝ):=by simp [q,actualStart]
  let r:=min R (2*q)
  have qr:q≤r:=le_min hl.le (by linarith only [q0])
  have cl:r≤q+q:=by dsimp only [r];rw [←two_mul];exact min_le_right _ _
  have rr:r≤R:=min_le_left _ _
  have width:r-q≤R:=by linarith only [rr,q0]
  have K:=true_right_block F (by positivity:0<(2:ℕ)^i) (z i) (good i) sg rev w0 r0 (qeq ▸ qr) (qeq ▸ cl)
    (qeq ▸ width) (rr.trans cap)
  dsimp only at K
  rw [←qeq] at K
  change |rightAtom F (z i) sg rev w R J q R - rightBrown F _ rev w R J q r|≤_
  rw [rightAtom_cut F (z i) sg rev w R J q R,←qeq,←two_mul]
  exact K.trans (mul_le_mul_of_nonneg_right (by linarith only [wu]) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
#print axioms right_prefix_uniform
end KiwiLean.R033

import KiwiLean.R400.LoopLogIncrement
import KiwiLean.R400.FixedMarkedWinding
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Unequal nonzero winding forces a compact noncusp anchor

The two nonzero, different winding counts cannot be hidden in one
cusp. A closed loop with these counts hits the fixed compact set
|w|≤2, |w|≥1/4, |w−1|≥1/4. For the infinity cusp the
single-valued logarithm of 1−1/w forces the two counts to be equal.
-/

namespace KiwiLean.R400.FixedCuspAnchor

open Complex Set Metric unitInterval
open scoped Topology
open LoopLogIncrement

def anchorCompact : Set ℂ :=
  closedBall (0:ℂ) 2 ∩ (ball (0:ℂ) (1/4))ᶜ ∩ (ball (1:ℂ) (1/4))ᶜ

theorem anchorCompact_isCompact : IsCompact anchorCompact :=
  ((isCompact_closedBall (0:ℂ) 2).inter_right isOpen_ball.isClosed_compl).inter_right
    isOpen_ball.isClosed_compl

theorem anchorCompact_avoids {w : ℂ} (hw : w∈anchorCompact) : w≠0 ∧ w≠1 := by
  exact ⟨fun e => hw.1.2 (e.symm ▸ mem_ball_self (by norm_num)),
    fun e => hw.2 (e.symm ▸ mem_ball_self (by norm_num))⟩

private theorem fixed_side {q : I→ℝ} {a : ℝ} (c : Continuous q)
    (avoid : ∀ i, q i≠a) : (∀ i, q i<a) ∨ (∀ i, a<q i) := by
  have h : IsPreconnected (range q) := isPreconnected_range c
  have o := h.ordConnected
  rcases (avoid 0).lt_or_gt with start | start
  · left
    intro t
    by_contra! e
    have hmid : a∈range q := o.out ⟨0,rfl⟩ ⟨t,rfl⟩ ⟨start.le,e⟩
    obtain ⟨u,hu⟩ := hmid
    exact avoid u hu
  · right
    intro t
    by_contra! e
    have hmid : a∈range q := o.out ⟨t,rfl⟩ ⟨0,rfl⟩ ⟨e,start.le⟩
    obtain ⟨u,hu⟩ := hmid
    exact avoid u hu

private theorem log_of_one_sub {F : I→ℂ} (c : Continuous F) (small : ∀ t, ‖F t‖<1)
    (loop : F 1=F 0) : ∃ A : C(I,ℂ),
      (∀ t, exp (A t)=1-F t) ∧ A 1=A 0 := by
  have slit (t : I) : 1-F t∈slitPlane := by
    apply mem_slitPlane_iff.2
    left
    simp only [sub_re,one_re]
    linarith [((abs_le.mp (abs_re_le_norm (F t))).2),small t]
  let A : C(I,ℂ) := ⟨fun t => log (1-F t),continuous_iff_continuousAt.2 (fun t =>
    (continuousAt_clog (slit t)).comp (f:=fun u => 1-F u) (continuous_const.sub c).continuousAt)⟩
  exact ⟨A,fun t => exp_log (slitPlane_ne_zero (slit t)),by change log (1-F 1)=log (1-F 0); rw [loop]⟩

theorem exists_compact_anchor_of_unequal_nonzero_windings {γ : I→ℂ} {m n : ℤ}
    (c : Continuous γ) (loop : γ 1=γ 0)
    (m0 : m≠0) (n0 : n≠0) (diff : m≠n)
    (w0 : HasLogIncrement γ m) (w1 : HasLogIncrement (fun t => γ t-1) n) :
    ∃ t : I, γ t∈anchorCompact := by
  by_contra! miss
  have not2 (t : I) : ‖γ t‖≠2 := by
    intro e
    apply miss t
    have lower : 1/4≤‖γ t-1‖ := by
      have h := norm_add_le (γ t-1) (1:ℂ)
      rw [sub_add_cancel,norm_one,e] at h
      linarith
    exact ⟨⟨mem_closedBall.mpr (by rw [dist_zero_right,e]),
      by simp only [mem_compl_iff,mem_ball,dist_zero_right,e,not_lt]; norm_num⟩,
      by simpa only [mem_compl_iff,mem_ball,dist_eq_norm,not_lt] using lower⟩
  rcases fixed_side c.norm not2 with bounded | large
  · have notHalf (t : I) : ‖γ t‖≠1/2 := by
      intro e
      apply miss t
      have lower : 1/4≤‖γ t-1‖ := by
        -- The triangle inequality for 1=(1-γ)+γ is the relevant orientation.
        have j := norm_add_le (1-γ t) (γ t)
        rw [sub_add_cancel,norm_one,e,norm_sub_rev] at j
        linarith
      exact ⟨⟨mem_closedBall.mpr (by rw [dist_zero_right,e]; norm_num),
        by simp only [mem_compl_iff,mem_ball,dist_zero_right,e,not_lt]; norm_num⟩,
        by simpa only [mem_compl_iff,mem_ball,dist_eq_norm,not_lt] using lower⟩
    rcases fixed_side c.norm notHalf with near0 | away0
    · obtain ⟨A,expA,ends⟩ := log_of_one_sub c (fun t => (near0 t).trans (by norm_num)) loop
      let B : C(I,ℂ) := ⟨fun t => A t+(Real.pi:ℂ)*Complex.I,A.continuous.add continuous_const⟩
      have B0 : HasLogIncrement (fun t => γ t-1) 0 := by
        refine ⟨B,?_,?_⟩
        · intro t
          change exp (A t+(Real.pi:ℂ)*Complex.I)=γ t-1
          rw [exp_add,expA,exp_pi_mul_I]
          ring
        · change A 1+(Real.pi:ℂ)*Complex.I=A 0+(Real.pi:ℂ)*Complex.I+turn 0
          rw [ends,turn_zero,add_zero]
      exact n0 (hasLogIncrement_unique w1 B0)
    · have near1 (t : I) : ‖γ t-1‖<1/4 := by
        by_contra! lower
        apply miss t
        exact ⟨⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact (bounded t).le),
          by simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt]; linarith [away0 t]⟩,
          by simpa only [mem_compl_iff,mem_ball,dist_eq_norm,not_lt] using lower⟩
      have small (t : I) : ‖1-γ t‖<1 := by rw [norm_sub_rev]; linarith [near1 t]
      obtain ⟨A,expA,ends⟩ := log_of_one_sub (F:=fun t => 1-γ t) (continuous_const.sub c) small
        (by rw [loop])
      have A0 : HasLogIncrement γ 0 := by
        refine ⟨A,fun t => ?_,by simp [ends]⟩
        rw [expA]
        rw [sub_sub_cancel]
      exact m0 (hasLogIncrement_unique w0 A0)
  · have nz (t : I) : γ t≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<2).trans (large t))
    have small (t : I) : ‖(γ t)⁻¹‖<1 := by
      rw [norm_inv,inv_lt_one₀]
      all_goals linarith [large t]
    obtain ⟨A,expA,ends⟩ := log_of_one_sub (F:=fun t => (γ t)⁻¹) (c.inv₀ nz) small
      (by rw [loop])
    obtain ⟨B,expB,endB⟩ := w0
    let D : C(I,ℂ) := ⟨fun t => B t+A t,B.continuous.add A.continuous⟩
    have read : HasLogIncrement (fun t => γ t-1) m := by
      refine ⟨D,?_,?_⟩
      · intro t
        change exp (B t+A t)=γ t-1
        rw [exp_add,expA,expB]
        rw [mul_sub,mul_one,mul_inv_cancel₀ (nz t)]
      · change B 1+A 1=B 0+A 0+turn m
        rw [endB,ends]
        ring
    exact diff (hasLogIncrement_unique read w1)


open FixedMarkedFactorization FixedMarkedWinding FixedBoundaryCrossing

/-- The actual marked functions hit the same compact target on their contour. -/
theorem actual_fixed_marks_hit_compact_anchor {R : ℝ} {f : ℂ→ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) :
    ∃ t : I, transformedF f (degreeCircle 23 (2*Real.pi*(t:ℝ)))∈anchorCompact := by
  obtain ⟨H0,H1,hc0,hc1,e0,e1,d0,d1⟩ := exists_fixed_count_logs marks
  let θ : I→ℝ := fun t => 2*Real.pi*(t:ℝ)
  have cθ : Continuous θ := continuous_const.mul continuous_subtype_val
  have θ0 : θ 0=0 := by simp [θ]
  have θ1 : θ 1=2*Real.pi := by simp [θ]
  let γ : I→ℂ := fun t => transformedF f (degreeCircle 23 (θ t))
  have cg : Continuous γ := by
    have h : γ=fun t => exp (H0 (θ t)) := funext (fun t => (e0 (θ t)).symm)
    rw [h]
    exact Complex.continuous_exp.comp (hc0.comp cθ)
  have lg : γ 1=γ 0 := by
    change transformedF f (degreeCircle 23 (θ 1))=transformedF f (degreeCircle 23 (θ 0))
    rw [θ1,θ0]
    congr 1
    simp [degreeCircle,Complex.ofReal_mul,Complex.exp_two_pi_mul_I]
  have w0 : HasLogIncrement γ 1 := by
    refine ⟨⟨fun t => H0 (θ t),hc0.comp cθ⟩,fun t => e0 (θ t),?_⟩
    change H0 (θ 1)=H0 (θ 0)+turn 1
    rw [θ1,θ0]
    simp only [turn,Int.cast_one,one_mul]
    linear_combination d0
  have w1 : HasLogIncrement (fun t => γ t-1) (-1) := by
    refine ⟨⟨fun t => H1 (θ t),hc1.comp cθ⟩,fun t => e1 (θ t),?_⟩
    change H1 (θ 1)=H1 (θ 0)+turn (-1)
    rw [θ1,θ0,turn_neg]
    simp only [turn,Int.cast_one,one_mul]
    linear_combination d1
  exact exists_compact_anchor_of_unequal_nonzero_windings cg lg (by norm_num) (by norm_num) (by norm_num) w0 w1

end KiwiLean.R400.FixedCuspAnchor

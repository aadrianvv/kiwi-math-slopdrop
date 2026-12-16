import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Contracting

/-! A weak quantitative Bloch disk sufficient for macroscopic clearance.
One compact half-disk derivative maximizer gives a controlled local
inverse via Banach's fixed-point theorem. No injectivity of the
original holomorphic map is assumed. -/

namespace KiwiLean.R398.Clearance

open Complex Filter Metric Set
noncomputable section

private theorem local_image_ball {f : ℂ → ℂ} {a c : ℂ} {r : ℝ} (hr : 0 < r) (hc : c ≠ 0)
    (hd : ∀ z ∈ closedBall a r, DifferentiableAt ℂ f z)
    (he : ∀ z ∈ closedBall a r, ‖deriv f z-c‖ ≤ ‖c‖/2) :
    ball (f a) (r*‖c‖/2) ⊆ f '' closedBall a r := by
  intro w hw
  let T := fun z : ℂ => z+(w-f z)/c
  have K : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have Tderiv (z : ℂ) (hz : z ∈ closedBall a r) :
      HasDerivAt T ((c-deriv f z)/c) z := by
    have hh := (hasDerivAt_id z).add (((hd z hz).hasDerivAt.const_sub w).div_const c)
    have h : (1:ℂ)+ -deriv f z/c = (c-deriv f z)/c := by field_simp; ring
    rw [h] at hh
    exact hh
  have bound (z : ℂ) (hz : z ∈ closedBall a r) : ‖deriv T z‖ ≤ 1/2 := by
    rw [(Tderiv z hz).deriv,norm_div,norm_sub_rev,div_le_iff₀ K]
    linarith [he z hz]
  have lip (x y : ℂ) (hx : x ∈ closedBall a r) (hy : y ∈ closedBall a r) :
      dist (T x) (T y) ≤ (1/2)*dist x y := by
    simpa only [dist_eq_norm] using
      (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (Tderiv z hz).differentiableAt) bound hy hx
  have hTa : dist (T a) a ≤ r/2 := by
    rw [mem_ball,dist_eq_norm] at hw
    rw [dist_eq_norm]
    change ‖a+(w-f a)/c-a‖ ≤ r/2
    rw [add_sub_cancel_left,norm_div,div_le_iff₀ K]
    linarith
  have preserve : MapsTo T (closedBall a r) (closedBall a r) := by
    intro z hz
    rw [mem_closedBall]
    have h := dist_triangle (T z) (T a) a
    have h' := lip z a hz (mem_closedBall_self hr.le)
    have hz' : dist z a ≤ r := hz
    linarith
  let D := closedBall a r
  let T₀ : D → D := preserve.restrict T D D
  let : Nonempty D := ⟨⟨a,mem_closedBall_self hr.le⟩⟩
  let : IsClosed D := isClosed_closedBall
  let : CompleteSpace D := IsClosed.completeSpace_coe
  let half : NNReal := 1/2
  have contract : ContractingWith half T₀ :=
    ⟨by exact_mod_cast (show (half:ℝ)<1 by norm_num [half]),LipschitzWith.of_dist_le_mul fun x y => lip x.val y.val x.property y.property⟩
  let z := contract.fixedPoint T₀
  have fixed : T (z:ℂ) = z := congrArg Subtype.val contract.fixedPoint_isFixedPt
  refine ⟨z.val,z.property,?_⟩
  have hzero : (w-f z.val)/c = 0 := by
    change z.val+(w-f z.val)/c = z.val at fixed
    exact add_left_cancel (fixed.trans (add_zero _).symm)
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hc)).symm

/-- An elementary Bloch inclusion, with a non-optimal explicit constant. -/
theorem exists_image_ball {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : 0 < ‖deriv f 0‖) :
    ∃ a : ℂ, ball a (‖deriv f 0‖/128) ⊆ f '' ball 0 1 := by
  let S := closedBall (0:ℂ) (1/2)
  let score := fun z : ℂ => (1/2-‖z‖)*‖deriv f z‖
  have hS : S ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdf := hd.deriv isOpen_ball
  have hdc : ContinuousOn score S := by
    unfold score
    exact (continuous_const.sub continuous_norm).continuousOn.mul (hdf.continuousOn.norm.mono hS)
  obtain ⟨c,hc,hmax⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ hdc
  have h0 := hmax (mem_closedBall_self (by norm_num) : (0:ℂ) ∈ S)
  change (1/2-‖(0:ℂ)‖)*‖deriv f 0‖ ≤ (1/2-‖c‖)*‖deriv f c‖ at h0
  rw [norm_zero,sub_zero] at h0
  let q := (1/2-‖c‖)/2
  let M := ‖deriv f c‖
  have hc' : ‖c‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_zero_right] using hc
  have hq : 0 < q := by
    by_contra hn
    have hz : (1:ℝ)/2-‖c‖ = 0 := by unfold q at hn; linarith
    rw [hz,zero_mul] at h0
    linarith
  have hM : 0 < M := by
    by_contra hn
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc') (le_of_not_gt hn)
    linarith
  have hD (z : ℂ) (hz : z ∈ closedBall c q) : z ∈ S ∧ ‖deriv f z‖ ≤ 2*M := by
    have hb : ‖z‖ ≤ 1/2-q := by
      have hh := dist_triangle z c 0
      rw [dist_zero_right,dist_zero_right] at hh
      have h := (mem_closedBall.mp hz)
      unfold q at *
      linarith
    have hzS : z ∈ S := by rw [show S = closedBall (0:ℂ) (1/2) from rfl,mem_closedBall,dist_zero_right]; linarith
    refine ⟨hzS,?_⟩
    have hmax' := hmax hzS
    change (1/2-‖z‖)*‖deriv f z‖ ≤ (1/2-‖c‖)*M at hmax'
    apply (le_of_mul_le_mul_left ?_ hq)
    calc
      q*‖deriv f z‖ ≤ (1/2-‖z‖)*‖deriv f z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (1/2-‖c‖)*M := hmax'
      _ = q*(2*M) := by unfold q; ring
  have hDD (z : ℂ) (hz : z ∈ closedBall c (q/2)) :
      ‖deriv (deriv f) z‖ ≤ 8*M/q := by
    have hsub : ball z (q/2) ⊆ closedBall c q := by
      intro y hy
      have h := dist_triangle y z c
      exact mem_closedBall.mpr (by linarith [mem_ball.mp hy,mem_closedBall.mp hz])
    have hcQ : z ∈ closedBall c q := closedBall_subset_closedBall (by linarith) hz
    have hBound : MapsTo (deriv f) (ball z (q/2)) (closedBall (deriv f z) (4*M)) := by
      intro y hy
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(hD y (hsub hy)).2,(hD z hcQ).2])
    have hh := Complex.norm_deriv_le_div_of_mapsTo_ball
      (hdf.mono (fun y hy => hS (hD y (hsub hy)).1)) hBound (by positivity)
    exact hh.trans_eq (by ring)
  let r := q/16
  have hr : 0 < r := by positivity
  have hsub : closedBall c r ⊆ closedBall c (q/2) := closedBall_subset_closedBall (by unfold r; linarith)
  have hsub' : closedBall c (q/2) ⊆ ball 0 1 :=
    fun z hz => hS (hD z (closedBall_subset_closedBall (by linarith) hz)).1
  have hnear (z : ℂ) (hz : z ∈ closedBall c r) : ‖deriv f z-deriv f c‖ ≤ M/2 := by
    have hh := (convex_closedBall c (q/2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hdf.differentiableAt (isOpen_ball.mem_nhds (hsub' hz))) hDD
      (mem_closedBall_self (by positivity)) (hsub hz)
    refine hh.trans ?_
    have hZ : ‖z-c‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hz
    calc
      _ ≤ (8*M/q)*r := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = _ := by unfold r; field_simp; norm_num
  have hi := local_image_ball hr (show deriv f c ≠ 0 from norm_pos_iff.mp hM)
    (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub' (hsub hz)))) hnear
  refine ⟨f c,(ball_subset_ball ?_).trans (hi.trans (Set.image_mono (hsub.trans hsub')))⟩
  have hE : r*M/2 = ((1/2-‖c‖)*M)/64 := by unfold r q; ring
  rw [show ‖deriv f c‖ = M from rfl,hE]
  linarith

/-- Omission of every pair separated by a fixed nonzero imaginary
period gives a derivative bound in its scale. -/
theorem derivative_le_of_no_period {f : ℂ → ℂ} {P : ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (havoid : ∀ z ∈ ball (0:ℂ) 1, ∀ w ∈ ball (0:ℂ) 1, f z-f w ≠ P) :
    ‖deriv f 0‖ ≤ 128*‖P‖ := by
  by_contra h
  have hl : 128*‖P‖ < ‖deriv f 0‖ := lt_of_not_ge h
  obtain ⟨a,ha⟩ := exists_image_ball hd (by linarith [norm_nonneg P])
  have hrad : ‖P‖ < ‖deriv f 0‖/128 := by linarith
  have hmem : a+P ∈ ball a (‖deriv f 0‖/128) := by rwa [mem_ball,dist_eq_norm,add_sub_cancel_left]
  obtain ⟨z,hz,hza⟩ := ha hmem
  obtain ⟨w,hw,hwa⟩ := ha (mem_ball_self (by linarith [norm_nonneg P]))
  exact havoid z hz w hw (by rw [hza,hwa,add_sub_cancel_left])

end
end KiwiLean.R398.Clearance

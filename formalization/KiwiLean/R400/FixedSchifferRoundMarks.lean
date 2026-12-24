import KiwiLean.R400.FixedSchifferRawMarks
import KiwiLean.R400.FixedSchifferFourierTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Straightening preserves actual mark multiplicities and first variations

Only the Beltrami equation on the source disk is needed. The safe
round-domain rescaling maintains both omissions and all simple marks,
and its O(t²) error preserves every genuine exterior mark velocity.
-/

namespace KiwiLean.R400.FixedSchifferRoundMarks

open Complex Set Metric Filter
open scoped Topology NNReal
open FixedSchifferRawMarks FixedSchifferStationarity FixedSchifferSmallSourceChange
open FixedSchifferStraighteningControl FixedSchifferFourierTransport

noncomputable section

def roundMark (h : ℂ→ℂ) (k : ℝ≥0) (z : ℂ) : ℂ :=
  bend h z/((1-(k:ℝ):ℝ):ℂ)

theorem analytic_round_straightening_of_disk_solution {g h μ : ℂ→ℂ}
    {R : ℝ} {k : ℝ≥0} (hk : k<1) (lip : LipschitzWith k h) (h0 : h 0=0)
    (dg : DifferentiableOn ℝ g (ball (0:ℂ) R)) (dh : Differentiable ℝ h)
    (raw : ∀ z∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ g z)=μ z*wirtinger (fderiv ℝ g z))
    (solve : ∀ z∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ (bend h) z)=μ z*wirtinger (fderiv ℝ (bend h) z)) :
    AnalyticOnNhd ℂ (roundStraighten hk lip g) (ball (0:ℂ) R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro w hw
  let scale : ℂ := ((1-(k:ℝ):ℝ):ℂ)
  let z := unbend hk lip (scale*w)
  have zIn : z∈ball (0:ℂ) R := unbend_scaled_disk hk lip h0 hw
  have hg : HasFDerivAt g (fderiv ℝ g z) z :=
    ((dg z zIn).differentiableAt (isOpen_ball.mem_nhds zIn)).hasFDerivAt
  have hx : DifferentiableAt ℝ (bend h) z := differentiableAt_id.add (dh z)
  have eq : wirtingerBar (fderiv ℝ g z)*wirtinger (fderiv ℝ (bend h) z) =
      wirtinger (fderiv ℝ g z)*wirtingerBar (fderiv ℝ (bend h) z) := by
    rw [raw z zIn,solve z zIn]
    ring
  have D := straightened_hasDerivAt hk lip hg hx.hasFDerivAt
    (bent_wirtinger_nonzero hk lip (dh z)) eq
  rw [show bend h z=scale*w from bend_unbend hk lip _] at D
  exact (D.comp w ((hasDerivAt_id w).const_mul scale)).differentiableAt.differentiableWithinAt

theorem round_straightened_moving_marks {g h μ : ℂ→ℂ} {R : ℝ} {k : ℝ≥0} {p : Fin 3→ℂ}
    (hk : k<1) (h0 : h 0=0) (lip : LipschitzWith k h)
    (dh : Differentiable ℝ h) (dg : DifferentiableOn ℝ g (ball (0:ℂ) R))
    (marks : RawMovingMarks R g p) (shifted : ∀ i, roundMark h k (p i)∈ball (0:ℂ) R)
    (raw : ∀ z∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ g z)=μ z*wirtinger (fderiv ℝ g z))
    (solve : ∀ z∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ (bend h) z)=μ z*wirtinger (fderiv ℝ (bend h) z)) :
    MovingMarks R (roundStraighten hk lip g) (fun i => roundMark h k (p i)) := by
  let scale : ℂ := ((1-(k:ℝ):ℝ):ℂ)
  let pull : ℂ→ℂ := fun w => unbend hk lip (scale*w)
  have scaleNZ : scale≠0 := Complex.ofReal_ne_zero.2
    ((sub_pos.mpr (by exact_mod_cast hk)).ne')
  have pullDisk : MapsTo pull (ball (0:ℂ) R) (ball (0:ℂ) R) := unbend_scaled_disk hk lip h0
  have roundBack (z : ℂ) : pull (roundMark h k z)=z := by
    change unbend hk lip (scale*(bend h z/scale))=z
    rw [show scale*(bend h z/scale)=bend h z by field_simp [scaleNZ],unbend_bend]
  have pullTo (w z : ℂ) : pull w=z ↔ w=roundMark h k z := by
    constructor
    · intro e
      change w=bend h z/scale
      apply (eq_div_iff scaleNZ).2
      rw [mul_comm,← bend_unbend hk lip (scale*w)]
      exact congrArg (bend h) e
    · rintro rfl
      exact roundBack z
  refine ⟨analytic_round_straightening_of_disk_solution hk lip h0 dg dh raw solve,
    shifted,?_,?_,?_,?_⟩
  · intro i j e
    exact marks.distinct ((roundBack (p i)).symm.trans ((congrArg pull e).trans (roundBack (p j))))
  · intro w hw
    exact (marks.zeros _ (pullDisk hw)).trans (pullTo w (p 0))
  · intro w hw
    exact (marks.ones _ (pullDisk hw)).trans ((pullTo w (p 1)).or (pullTo w (p 2)))
  · intro i
    exact round_straightening_mark_simple hk lip (dh _) (marks.analyticAt i).differentiableAt
      (marks.simple i) (raw _ (marks.inDisk i)) (solve _ (marks.inDisk i))

/-- Eventual genuinely holomorphic competitors preserve the prescribed velocities.
No regularity in t is assumed for the selected solutions h_t. -/
theorem exists_moving_marks_from_quadratic_solution
    {R A : ℝ} {g μ : ℝ→ℂ→ℂ} {h : ℝ→ℂ→ℂ} {k : ℝ→ℝ≥0}
    {z w : Fin 3→ℂ} {p : ℝ→Fin 3→ℂ}
    (Rp : 0<R) (zIn : ∀ i, z i∈ball (0:ℂ) R)
    (base : ∀ i, p 0 i=z i) (velocity : ∀ i, HasDerivAt (fun t => p t i) (w i) 0)
    (solutions : ∀ t, k t<1 ∧ (k t:ℝ)≤1/2 ∧ (k t:ℝ)≤A*t^2 ∧
      h t 0=0 ∧ LipschitzWith (k t) (h t) ∧ Differentiable ℝ (h t))
    (rawMarks : ∀ᶠ t : ℝ in nhds (0:ℝ), RawMovingMarks R (g t) (p t))
    (matched : ∀ᶠ t : ℝ in nhds (0:ℝ),
      DifferentiableOn ℝ (g t) (ball (0:ℂ) R) ∧
      (∀ u∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ (g t) u)=μ t u*wirtinger (fderiv ℝ (g t) u)) ∧
      ∀ u∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ (bend (h t)) u)=μ t u*wirtinger (fderiv ℝ (bend (h t)) u)) :
    ∃ q : ℝ→Fin 3→ℂ, (∀ i, q 0 i=z i) ∧ (∀ i, HasDerivAt (fun t => q t i) (w i) 0) ∧
      ∀ᶠ t : ℝ in nhds (0:ℝ), ∃ F : ℂ→ℂ, MovingMarks R F (q t) := by
  let q : ℝ→Fin 3→ℂ := fun t i => roundMark (h t) (k t) (p t i)
  have kZero : k 0=0 := by
    apply NNReal.eq
    exact le_antisymm (by simpa using (solutions 0).2.2.1) (k 0).2
  have hZero (u : ℂ) : h 0 u=0 := by
    have b := (solutions 0).2.2.2.2.1.dist_le_mul u 0
    rw [(solutions 0).2.2.2.1,kZero,NNReal.coe_zero,zero_mul] at b
    exact dist_eq_zero.mp (le_antisymm b dist_nonneg)
  have qZero (i : Fin 3) : q 0 i=p 0 i := by
    simp [q,roundMark,bend,hZero,kZero]
  have retain (i : Fin 3) : HasDerivAt (fun t => q t i) (w i) 0 := by
    apply marked_velocity_of_quadratic_straightening (straighten:=fun t => roundMark (h t) (k t))
      (velocity i) (4*A*R) (qZero i)
    filter_upwards [rawMarks] with t data
    have bounded : ‖p t i‖≤R := (by simpa only [mem_ball,dist_zero_right] using data.inDisk i : ‖p t i‖<R).le
    have err := rescaled_bend_mark_error (solutions t).2.1 (solutions t).2.2.2.2.1
      (solutions t).2.2.2.1 bounded
    refine err.trans ?_
    have mulBound := mul_le_mul_of_nonneg_right (solutions t).2.2.1 (show 0≤4*R by positivity)
    nlinarith
  have nearDisk (i : Fin 3) : ∀ᶠ t : ℝ in nhds (0:ℝ), q t i∈ball (0:ℂ) R :=
    (retain i).continuousAt.eventually (isOpen_ball.mem_nhds (by simpa only [qZero i,base i] using zIn i))
  refine ⟨q,fun i => (qZero i).trans (base i),retain,?_⟩
  filter_upwards [rawMarks,matched,eventually_all.2 nearDisk] with t data d inside
  obtain ⟨hk,_,_,h0,lip,dh⟩ := solutions t
  exact ⟨_,round_straightened_moving_marks hk h0 lip dh d.1 data inside d.2.1 d.2.2⟩

end
end KiwiLean.R400.FixedSchifferRoundMarks

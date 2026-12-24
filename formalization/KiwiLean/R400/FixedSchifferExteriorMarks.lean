import KiwiLean.R400.FixedSchifferMarkInverse
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior marked preimages are unique and simple

Uniform closeness of the actual damped motion forces every exterior
preimage of a selected mark into its local inverse neighborhood.
This gives exterior uniqueness, not merely the existence of one
correctly moving branch. The complex derivative stays nonzero there.
The transition collar and normalized Beltrami solve are separate.
-/

namespace KiwiLean.R400.FixedSchifferExteriorMarks

open Set Metric Filter Complex
open scoped Topology
open FixedSchifferExterior FixedSchifferMarkInverse
noncomputable section

private theorem lift_eq (C : ℝ) (v : ℂ→ℂ) (t : ℝ) (u : ℂ) :
    liftedMotion C v ((t:ℂ),u)=((t:ℂ),adjustedMotion C v t u) := by
  simp only [liftedMotion,adjustedMotion,ofReal_add,ofReal_one,ofReal_mul,ofReal_pow]

private theorem uniform_into_inverse_region {s : Set ℂ} {R M C : ℝ}
    {v : ℂ → ℂ} {δ : ℝ} (nonneg : 0≤C) (δpos : 0<δ)
    (zBound : ∀ y∈s, ‖y‖≤R) (vBound : ∀ y∈s, ‖v y‖≤M) :
    ∀ᶠ t : ℝ in nhds (0:ℝ), ∀ u∈s, dist (adjustedMotion C v t u) u<δ := by
  let envelope : ℝ→ℝ := fun t => C*t^2*(R+M)+|t| * M
  have econt : ContinuousAt envelope 0 := by fun_prop
  have e0 : envelope 0<δ := by simpa [envelope] using δpos
  have eSmall := econt.eventually (isOpen_Iio.mem_nhds e0)
  have tSmall : ∀ᶠ t : ℝ in nhds (0:ℝ), |t|<1 :=
    (continuous_abs.continuousAt (x:=0)).eventually (isOpen_Iio.mem_nhds (by norm_num : |(0:ℝ)| ∈ Iio (1:ℝ)))
  filter_upwards [eSmall,tSmall] with t ht hSmall u us
  have approx := adjustedMotion_uniform_error nonneg hSmall.le (zBound u us) (vBound u us)
  have normProd : ‖(t:ℂ)*v u‖ ≤ |t| * M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (vBound u us) (abs_nonneg _)
  rw [dist_eq_norm]
  calc
    ‖adjustedMotion C v t u-u‖ =
        ‖(adjustedMotion C v t u-u-(t:ℂ)*v u)+(t:ℂ)*v u‖ := by congr 1; ring
    _ ≤ envelope t := (norm_add_le _ _).trans (add_le_add approx normProd)
    _ < δ := ht

theorem exists_unique_simple_mark_preimage_on_open {s : Set ℂ} {v : ℂ → ℂ} {z : ℂ}
    {C R M : ℝ} (nonneg : 0≤C) (op : IsOpen s) (zIn : z∈s)
    (av : AnalyticOnNhd ℂ v s)
    (zBound : ∀ y∈s, ‖y‖≤R) (vBound : ∀ y∈s, ‖v y‖≤M) :
    ∃ p : ℝ→ℂ, p 0=z ∧ HasDerivAt p (-(v z)) 0 ∧
      ∀ᶠ t : ℝ in nhds (0:ℝ), p t∈s ∧ deriv (adjustedMotion C v t) (p t) ≠ 0 ∧
        ∀ u∈s, adjustedMotion C v t u=z ↔ u=p t := by
  obtain ⟨p,start,dp,moves⟩ := exists_moving_preimage (av z zIn) C
  have ds := liftedMotion_strict_deriv (av z zIn) C
  let L := ds.localInverse (liftedMotion C v) (shear (v z)) (0,z)
  obtain ⟨δ,δpos,leftInBall⟩ :=
    Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ q in nhds ((0:ℂ),z),
      L (liftedMotion C v q)=q from ds.eventually_left_inverse)
  have timeSmall : ∀ᶠ t : ℝ in nhds (0:ℝ), |t|<δ :=
    (continuous_abs.continuousAt (x:=0)).eventually
      (isOpen_Iio.mem_nhds (by simpa : |(0:ℝ)| ∈ Iio δ))
  have closeness := uniform_into_inverse_region nonneg δpos zBound vBound
  have pNear : ∀ᶠ t : ℝ in nhds (0:ℝ), dist (p t) z < δ ∧ p t∈s := by
    have N : ball z δ ∩ s ∈ nhds (p 0) := by
      rw [start]
      exact (isOpen_ball.inter op).mem_nhds ⟨mem_ball_self δpos,zIn⟩
    exact dp.continuousAt.eventually N
  have dCont : ContinuousAt (fun t : ℝ => deriv v (p t)) 0 := by
    have atMark : ContinuousAt (deriv v) (p 0) := by
      rw [start]
      exact (av z zIn).deriv.continuousAt
    exact atMark.comp dp.continuousAt
  have nCont : ContinuousAt (fun t : ℝ => (1:ℂ)+(t:ℂ)*deriv v (p t)) 0 :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul dCont)
  have nNZ : ∀ᶠ t : ℝ in nhds (0:ℝ), (1:ℂ)+(t:ℂ)*deriv v (p t) ≠ 0 :=
    nCont.eventually (isOpen_compl_singleton.mem_nhds (by simp))
  refine ⟨p,start,dp,?_⟩
  filter_upwards [moves,timeSmall,closeness,pNear,nNZ] with t hp ht hClose hNear hNZ
  have d : HasDerivAt (adjustedMotion C v t)
      ((1+(t:ℂ)*deriv v (p t))/((1+C*t^2:ℝ):ℂ)) (p t) :=
    ((hasDerivAt_id (p t)).add
      ((av (p t) hNear.2).differentiableAt.hasDerivAt.const_mul (t:ℂ))).div_const _
  have dNZ : deriv (adjustedMotion C v t) (p t) ≠ 0 := by
    rw [d.deriv]
    have cp : (0:ℝ)<1+C*t^2 := by positivity
    exact div_ne_zero hNZ (Complex.ofReal_ne_zero.2 cp.ne')
  refine ⟨hNear.2,dNZ,?_⟩
  intro u us
  constructor
  · intro moved
    have inBox (y : ℂ) (near : dist y z<δ) : ((t:ℂ),y) ∈ ball ((0:ℂ),z) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      refine ⟨?_,near⟩
      simpa only [dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using ht
    have uNear : dist u z<δ := by
      rw [dist_comm,← moved]
      exact hClose u us
    have pu := leftInBall ((t:ℂ),p t) (inBox (p t) hNear.1)
    have uu := leftInBall ((t:ℂ),u) (inBox u uNear)
    rw [lift_eq,hp] at pu
    rw [lift_eq,moved] at uu
    exact congrArg Prod.snd (uu.symm.trans pu)
  · rintro rfl
    exact hp

theorem exists_unique_simple_mark_preimage_exterior
    {R r C : ℝ} {x z : ℂ} {v : ℂ→ℂ} (nonneg : 0≤C)
    (zIn : z∈exterior R r x) (analytic : AnalyticOnNhd ℂ v (closedExterior R r x)) :
    ∃ p : ℝ→ℂ, p 0=z ∧ HasDerivAt p (-(v z)) 0 ∧
      ∀ᶠ t : ℝ in nhds (0:ℝ), p t∈exterior R r x ∧
        deriv (adjustedMotion C v t) (p t) ≠ 0 ∧
        ∀ u∈exterior R r x, adjustedMotion C v t u=z ↔ u=p t := by
  have included : exterior R r x ⊆ closedExterior R r x :=
    inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 ball_subset_closedBall)
  have compact : IsCompact (closedExterior R r x) :=
    (isCompact_closedBall 0 R).of_isClosed_subset
      (isClosed_closedBall.inter isOpen_ball.isClosed_compl) inter_subset_left
  have bounded := (compact.image_of_continuousOn analytic.continuousOn).isBounded
  obtain ⟨M,hM⟩ := bounded.exists_norm_le
  apply exists_unique_simple_mark_preimage_on_open nonneg
    (isOpen_ball.inter isClosed_closedBall.isOpen_compl) zIn (analytic.mono included)
    (R:=R) (M:=M)
  · intro u hu
    simpa only [mem_closedBall,dist_zero_right] using (included hu).1
  · intro u hu
    exact hM _ ⟨u,included hu,rfl⟩

end
end KiwiLean.R400.FixedSchifferExteriorMarks

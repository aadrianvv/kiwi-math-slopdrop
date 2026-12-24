import KiwiLean.R404.Dec23ArmWindowPropagation
import KiwiLean.R404.Dec23PowerAnnulusWiden
/-! An all-scale lower estimate from one fraction of the window, with
no monotonicity assumption in the Bernoulli parameter. This is the
direction not provided by the earlier upper-only SpatialArmWindow. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open RectPivotal

theorem two_sided_arms_widen {a δ b q k U:ℝ} (ap:0<a) (δp:0<δ) (bp:0<b)
    (qp:0<q) (q1:q≤1) (kp:0<k) (Up:0<U):
    ∃ k' U':ℝ,0<k' ∧ 0<U' ∧ ∀ᶠ R:ℝ in atTop, ∀p:Set.Icc (0:ℝ) 1,
      StripWindow p q ⌊a*R⌋₊ →
      (∀ L:ℕ,0<L→(L:ℝ)≤δ*R→k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U*(L:ℝ)^(-armExponent)) →
      ∀L:ℕ,0<L→(L:ℝ)≤b*R→k'*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U'*(L:ℝ)^(-armExponent) := by
  apply widen_from_propagated_probability (fun p L=>(siteLaw p).real (fullPlaneArm 0 L)) StripWindow
    (by norm_num [armExponent]) _ _ ap δp bp qp q1 kp Up
  · intro p i j ij
    exact measureReal_mono (fun _ ⟨x,hx,w⟩=>⟨x,ij.trans hx,w⟩)
  · intro p q m t L J window hm ht hJ lt shape width circumference
    exact StripWindow.propagate_origin_arm window hm ht hJ lt shape width circumference

#print axioms two_sided_arms_widen
end KiwiLean.R404.Triangular

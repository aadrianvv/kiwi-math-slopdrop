import KiwiLean.R404.TileNormal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! The extremal problem for the direct map. Its admissible
functions have holomorphic left inverses throughout the image. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {U : Set ℂ} {f : ℂ → ℂ}

structure IntoDisk (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f U
  into : MapsTo f U (ball 0 1)
  inj : InjOn f U
  regular : ∀ z ∈ U, deriv f z ≠ 0

def Candidate (U : Set ℂ) (f : ℂ → ℂ) := IntoDisk U f ∧ f 0 = 0

theorem IntoDisk.inverse (h : IntoDisk U f) (op : IsOpen U) :
    DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨z,hz,rfl⟩
  have d := (h.diff.analyticOnNhd op z hz).hasStrictDerivAt
  have e := d.to_local_left_inverse (h.regular z hz) (g := Function.invFunOn f U)
    ((op.eventually_mem hz).mono fun _ m => h.inj.leftInvOn_invFunOn m)
  exact e.hasDerivAt.differentiableAt.differentiableWithinAt

def slopes (U : Set ℂ) := {r : ℝ | ∃ f, Candidate U f ∧ ‖deriv f 0‖ = r}

theorem slopes_pos (bd : Bornology.IsBounded U) :
    ∃ r ∈ slopes U, 0 < r := by
  obtain ⟨M,cap⟩ := bd.exists_norm_le
  let c : ℂ := |M|+1
  have value : ‖c‖ = |M|+1 := by
    unfold c
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < |M|+1)]
  have cp : c ≠ 0 := norm_pos_iff.mp (by rw [value]; positivity)
  let f := fun z : ℂ => z/c
  have d (z : ℂ) : HasDerivAt f (1/c) z := (hasDerivAt_id' z).div_const _
  have nz (z : ℂ) : deriv f z ≠ 0 := by rw [(d z).deriv];exact div_ne_zero one_ne_zero cp
  refine ⟨_,⟨f,⟨⟨fun z _ => (d z).differentiableAt.differentiableWithinAt,?_,?_,
    fun z _ => nz z⟩,zero_div c⟩,rfl⟩,norm_pos_iff.mpr (nz 0)⟩
  · intro z hz
    rw [mem_ball_zero_iff,show f z = z/c from rfl,norm_div,div_lt_one (norm_pos_iff.mpr cp),value]
    exact ((cap z hz).trans (le_abs_self M)).trans_lt (lt_add_one _)
  exact fun _ _ _ _ e => div_left_inj' cp |>.mp e

theorem slopes_bdd (op : IsOpen U) (zero : 0 ∈ U) : BddAbove (slopes U) := by
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds zero)
  refine ⟨1/r,?_⟩
  rintro _ ⟨f,⟨h,z⟩,rfl⟩
  exact Complex.norm_deriv_le_div_of_mapsTo_ball (h.diff.mono sub)
    (by rw [z]; exact fun _ m => ball_subset_closedBall (h.into (sub m))) rp

#print axioms IntoDisk.inverse
#print axioms slopes_pos
#print axioms slopes_bdd

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain

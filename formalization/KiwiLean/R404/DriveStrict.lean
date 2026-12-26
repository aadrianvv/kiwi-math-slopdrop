import KiwiLean.R404.DriveLinks
import KiwiLean.R398.PeelSquarePaths
import KiwiLean.R398.ExteriorPath

/-! The conformal clock is strictly increasing on every genuine move.
Equality in Schwarz's lemma would put the removed tile center back in
the surviving domain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem zoom_strict {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    {u δ : ℝ} (Z : Zoom D E p u δ) : 0 < δ := by
  refine (duration Z.transition).lt_of_ne ?_
  intro eq
  have inside : MapsTo E.map (ball 0 1) (tileRegion V) :=
    fun _ hz => tileRegion_mono Z.toExchange.sub (E.into hz)
  let f := D.project ∘ E.map
  have zero : f 0 = 0 := by simp [f,E.zero,D.toDiskMap.back_zero]
  have target : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [zero]
    exact fun _ hz => ball_subset_closedBall (D.onto (inside hz))
  have deriv : dslope f 0 0 = 1 := by
    have d : DifferentiableAt ℂ D.project (E.map 0) := E.zero.symm ▸ D.toDiskMap.back_differentiable
    unfold f
    rw [dslope_same,
      (d.hasDerivAt.comp 0 E.toDiskMap.differentiable.hasDerivAt).deriv,
      E.zero,D.toDiskMap.deriv_project,E.toDiskMap.deriv_map,mul_comm,← div_eq_mul_inv,
      ← Complex.ofReal_div,← D.change_deriv E,Z.center,← eq]
    simp
  have pure := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
    (D.back.1.comp E.regular.1 inside) target (mem_ball_self zero_lt_one)
    (by change ‖dslope f 0 0‖ = _;rw [deriv,norm_one,div_one])
  have old := Banks.center_in Z.member
  have mem := D.onto old
  have id : D.project (E.map (D.project (center p))) = D.project (center p) := by
    have e := pure mem
    change f _ = f 0 + (_ - 0) • dslope f 0 0 at e
    rw [zero,deriv,sub_zero,smul_eq_mul,mul_one,zero_add] at e
    exact e
  have e := congrArg D.map id
  rw [D.right (subset_closure (inside mem)),D.right (subset_closure old)] at e
  have new := E.into mem
  rw [e] at new
  have gone : p ∉ W := by rw [Z.kept];exact fun hp => (keep_mem hp).2 rfl
  exact exterior_ball_half gone (mem_ball_self (by norm_num)) new

theorem no_stall {ι : Type} {X : ι → Frame} {M : ∀ i, Pointed (X i).sites}
    {u : ℝ} {i j : ι} {w : ℝ} (R : Route X M u i j w)
    (zero : dt (X i).state (X j).state = 0) : w = 0 := by
  cases R with
  | start => rfl
  | move prev _ zoom =>
    have p := prev.elapsed
    have q := zoom_strict zoom
    unfold dt at *
    linarith

#print axioms no_stall

end
end KiwiLean.R404.Triangular.Drive

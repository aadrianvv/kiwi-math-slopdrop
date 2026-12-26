import KiwiLean.R398.KSMarkedCardy

/-! A uniform estimate on the entire four-gap region.
The finite identities and local moduli from the arm calculation
allow all these angles, even outside the two driving tests. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

theorem finite_data : ∃ M : ℝ, ∀ {V : Set Site} (dom : Domain V)
    (D : Pointed V), M ≤ radius V → ∀ z : Triple, MidMarks D z → Wide z →
      ∃ F, FiniteData D dom z F := by
  obtain ⟨M,large⟩ := eventually_atTop.mp KS.Hex.eventually_fine
  refine ⟨M,?_⟩
  intro V dom D hi z marks w
  let : Finite V := dom.1.to_subtype
  obtain ⟨A,pos⟩ := Anchors.exists_positioned marks w
  obtain ⟨fine,tiny⟩ := large (radius V) hi
  refine ⟨A.F,fun u _ => A.F_norm u,boundaryPairs_actual dom pos w,?_,
    A.closedForm (through_order dom pos w),pos.box dom,pos.chart dom w fine tiny⟩
  rw [fourthPair_actual dom pos w (marks.2 2),mul_comm]

theorem local_control : ∃ η L M : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < L ∧
    ∀ {V : Set Site} (dom : Domain V) (D : Pointed V), M ≤ radius V →
      ∀ z : Triple, MidMarks D z → Wide z →
        ∃ F, BoundaryControl D dom z F η L ∧ Grid.ClosedForm V F ∧ Grid.InteriorControl V F η L := by
  obtain ⟨M,build⟩ := finite_data
  obtain ⟨ξ,K,xp,kp,box⟩ := critical_boxArm_power
  obtain ⟨θ,A,N,tp,ap,chart⟩ := critical_chartArm_power
  let η := min 1 (min ξ θ)
  let L := 8192+8192*K+2*A
  have ep : 0 < η := lt_min zero_lt_one (lt_min xp tp)
  have es : η ≤ 1 := min_le_left _ _
  have small : η ≤ min ξ θ := min_le_right _ _
  refine ⟨η,L,max 1 (max M N),ep,es,by unfold L;positivity,?_⟩
  intro V dom D hi z mid w
  obtain ⟨one,mn⟩ := max_le_iff.mp hi
  obtain ⟨m,n⟩ := max_le_iff.mp mn
  obtain ⟨F,f⟩ := build dom D m z mid w
  refine ⟨F,⟨f.norm,f.lines,f.fourth,?_⟩,f.closed,
    f.interior_modulus box ep es (small.trans (min_le_left _ _)) kp
      (by unfold L;linarith) (by unfold L;linarith)⟩
  intro r low sm u hu i t ht arc close
  have le := chart V dom D n r low sm t
  have rp : 0 < r := (rpow_pos_of_pos (zero_lt_one.trans_le one) _).trans_le low
  have raise := rpow_le_rpow_of_exponent_ge rp (by linarith only [sm])
    (small.trans (min_le_right _ _))
  apply (f.boundary r low sm u hu i t ht arc close).trans
  apply (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc]
  exact mul_le_mul (by unfold L;linarith) raise (by positivity) (by unfold L;positivity)

#print axioms local_control

end
end KiwiLean.R404.Triangular.QuadLimit

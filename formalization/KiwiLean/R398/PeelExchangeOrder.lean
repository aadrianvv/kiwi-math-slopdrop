import KiwiLean.R398.PeelExchange
import KiwiLean.R398.PeelAtlas

/-!
# Lifts and physical boundary points

The signed tip step is obtained from the two actual tips by taking
the principal argument of their quotient. Avoiding the removed
closed tile gives a positive separation from the new open arc.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed

variable {V W : Set Site} (D : Pointed V) (E : Pointed W)

def step := Complex.arg (D.d⁻¹ * E.d)

theorem step_principal : |D.step E| ≤ π := Complex.abs_arg_le_pi _

theorem turn : D.d * direction (D.step E) = E.d := by
  rw [step,argument,mul_inv_cancel_left₀ D.nz]
  rw [norm_mul,norm_inv,D.unit,E.unit,inv_one,one_mul]

def physical (t : ℝ) := E.map (D.d * direction t)

theorem join (t : ℝ) : D.physical E (t+D.step E) = E.edge t := by
  have eq : direction (t+D.step E) = direction (D.step E) * direction t := by
    rw [add_comm];exact ray_add _ _
  rw [physical,eq,← mul_assoc,D.turn]
  rfl

theorem disk_value {a t : ℝ} (same : D.physical E t = D.edge a) :
    D.change E (direction t) = direction a := by
  change D.relative (D.physical E t) = _
  rw [same,D.relative_edge]

theorem off {p : Site} {b : ℝ} (far : D.physical E b ∉ tile p) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, D.physical E t ∈ tile p → η ≤ dist (direction t) (direction b) := by
  have reg : ContinuousOn (fun z => E.map (D.d*z)) (closure (ball (0:ℂ) 1)) :=
    E.regular.2.comp (by fun_prop) (D.rotate.closure (by fun_prop))
  have mem (t : ℝ) : direction t ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,Boundary.unit]
  have pre := (reg (direction b) (mem b)).preimage_mem_nhdsWithin
    ((tile_closed p).isOpen_compl.mem_nhds far)
  obtain ⟨η,pos,le⟩ := Metric.mem_nhdsWithin_iff.mp pre
  refine ⟨η,pos,fun t hit => le_of_not_gt fun lt => ?_⟩
  exact le ⟨mem_ball.mpr lt,mem t⟩ hit

end Pointed

namespace Exchange

variable {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    {r h : ℝ} (B : Exchange D E p)

include B

theorem tip_step (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) : |D.step E| ≤ 24*h := by
  have rs : r < 1 := by linarith only [sm.le,sm.tiny]
  apply (B.matching mesh rp rs).replaced sm (D.step_principal E)
  exact B.close mesh (by rw [D.turn];exact B.finish)

theorem drift (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h)
    {a t : ℝ} (same : D.physical E t = D.edge a) (branch : |t-a| ≤ π) :
    |t-a| ≤ 22*h := by
  have rs : r < 1 := by linarith only [sm.le,sm.tiny]
  exact (B.matching mesh rp rs).retained sm branch (D.disk_value E same)

theorem old_arc (mesh : D.Mesh r) {x : ℝ} (principal : |x| ≤ π)
    (hit : D.edge x ∈ tile p) : |x| ≤ 2*r := by
  have cmp := mesh p B.member _ hit _ B.start
  rw [← D.relative_dist,← D.edge_zero,D.relative_edge,D.relative_edge,at_zero] at cmp
  exact (Boundary.principal principal).trans (mul_le_mul_of_nonneg_left cmp (by norm_num))

end Exchange
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

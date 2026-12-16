import KiwiLean.R398.PeelGapLift

/-!
# The retained interval spans the middle of the old turn

An absolute-size subinterval survives, and a point away from both
old slit endpoints is still in the image. This fixes the branch for
the estimates at the endpoints on both circles.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p) {r h : ℝ}

theorem broad (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) :
    1/2 < G.b-G.a ∧ ∃ t ∈ Ioo G.a G.b, G.pos t ∈ Ioo (1/4) (2*π-1/4) := by
  have pair {s m : ℝ} (mm : m = 0 ∨ m = 2*π) (low : 1/2 ≤ s)
      (top : s+1+h ≤ 2*π-1/4)
      (after : G.a ≤ s+m) (before : s+1+h+m ≤ G.a+2*π) :
      1/2 < G.b-G.a ∧ ∃ t ∈ Ioo G.a G.b, G.pos t ∈ Ioo (1/4) (2*π-1/4) := by
    obtain ⟨x,hx,cx,near⟩ := G.anchor mesh rp sm mm (by linarith only [low])
      (by linarith only [top]) after (by linarith only [before])
    obtain ⟨y,hy,cy,_⟩ := G.anchor mesh rp sm mm (by linarith only [low]) top
      (by linarith only [after]) before
    exact ⟨by linarith only [cx.2,cy.1,sm.tiny,hx.1,hy.2],x,hx,
      by linarith only [(abs_le.mp near).1,low],by linarith only [(abs_le.mp near).2,top,sm.pos]⟩
  rcases le_total G.a π with early|late
  · exact pair (s := 2*π-3/2) (m := 0) (Or.inl rfl) (by linarith only [two_le_pi])
      (by linarith only [sm.tiny]) (by linarith only [early,two_le_pi])
      (by linarith only [G.low,sm.tiny])
  · exact pair (s := 1/2) (m := 2*π) (Or.inr rfl) (by norm_num)
      (by linarith only [sm.tiny,two_le_pi]) (by linarith only [G.high])
      (by linarith only [late,sm.tiny,two_le_pi])

include G in
theorem old_near (mesh : D.Mesh r) {u : ℝ} (bounds : u ∈ Icc 0 (2*π))
    (hit : D.edge u ∈ tile p) : u ≤ 2*r ∨ 2*π-u ≤ 2*r := by
  have close := mesh p G.member _ hit _ G.start
  rw [D.edge_dist] at close
  rcases le_total u π with half|half
  · left
    have le := Boundary.lower (show |u-0| ≤ π by rwa [sub_zero,abs_of_nonneg bounds.1])
    rw [sub_zero,abs_of_nonneg bounds.1] at le
    linarith only [le,close]
  · right
    have le := Boundary.lower (show |u-2*π| ≤ π by
      rw [abs_of_nonpos (sub_nonpos.mpr bounds.2)]
      linarith only [half])
    have turn : direction (2*π) = direction 0 := by
      rw [show 2*π = 0+2*π by ring,Boundary.periodic]
    rw [turn,abs_of_nonpos (sub_nonpos.mpr bounds.2)] at le
    linarith only [le,close]

theorem signed {t : ℝ} (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h)
    (ht : G.E.edge t ∈ tile p) : |D.step (G.E.repoint t)| ≤ 24*h :=
  (G.exchange mesh rp sm ht).tip_step mesh rp sm

theorem step_direction (t : ℝ) : direction (D.step (G.E.repoint t)) = direction t := by
  apply mul_left_cancel₀ D.nz
  rw [D.turn]
  change G.E.d * direction t = _
  rw [G.axis]

theorem signed_size (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) :
    D.step (G.E.repoint G.a) - D.step (G.E.repoint G.b) = G.a+2*π-G.b := by
  obtain ⟨la,ha⟩ := abs_le.mp (G.signed mesh rp sm G.on_left)
  obtain ⟨lb,hb⟩ := abs_le.mp (G.signed mesh rp sm G.on_right)
  apply turn_injective (by rw [abs_lt];constructor <;>
    linarith only [la,ha,lb,hb,sm.tiny,(G.broad mesh rp sm).1,G.short,two_pi_pos,two_le_pi])
  have sub (x y : ℝ) : direction (x-y) * direction y = direction x := by
    have eq : direction (x-y+y) = direction (x-y) * direction y := ray_add _ _
    rwa [sub_add_cancel,eq_comm] at eq
  have nz : direction G.b ≠ 0 := norm_ne_zero_iff.mp ((Boundary.unit _).trans_ne one_ne_zero)
  apply mul_right_cancel₀ nz
  rw [sub (G.a+2*π) G.b,Boundary.periodic,← G.step_direction G.b,sub,G.step_direction]

end Gap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

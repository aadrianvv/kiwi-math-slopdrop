import KiwiLean.R398.PeelGapEnds
import KiwiLean.R398.PeelGapWidth

/-!
# Transport along the surviving interval

The old portion which is lost has total angular width at most four
tile diameters. Every interior point of the surviving old arc has a
unique new coordinate, increasing with the old coordinate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Splice {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p) where
  r : ℝ
  h : ℝ
  mesh : D.Mesh r
  rp : 0 ≤ r
  sm : Small r h
  u : ℝ
  v : ℝ
  left : (G.a,u) ∈ G.trace
  right : (G.b,v) ∈ G.trace

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p)

theorem splice {r h : ℝ} (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) :
    ∃ S : Splice G, S.r = r := by
    obtain ⟨⟨a,u⟩,left,eq⟩ := G.trace_all (left_mem_Icc.mpr G.ab.le)
    obtain ⟨⟨b,v⟩,right,eq'⟩ := G.trace_all (right_mem_Icc.mpr G.ab.le)
    change a = G.a at eq
    change b = G.b at eq'
    subst a b
    exact ⟨⟨r,h,mesh,rp,sm,u,v,left,right⟩,rfl⟩

end Gap

namespace Splice

variable {V : Set Site} {p : Site} {D : Pointed V} {G : Gap D p} (S : Splice G)

include S in
theorem mono : StrictMonoOn G.pos (Ioo G.a G.b) := G.orientation S.mesh S.rp S.sm

theorem limits {t : ℝ} (ht : t ∈ Ioo G.a G.b) : G.pos t ∈ Ioo S.u S.v :=
  ⟨G.trace_low S.mono S.left ht,G.trace_high S.mono S.right ht⟩

theorem un : 0 ≤ S.u := (G.trace_limits S.left).2.1
theorem vt : S.v ≤ 2*π := (G.trace_limits S.right).2.2

theorem uv : S.u < S.v := by
  obtain ⟨t,ta,tb⟩ := exists_between G.ab
  exact (S.limits ⟨ta,tb⟩).1.trans (S.limits ⟨ta,tb⟩).2

theorem at_left : D.edge S.u = G.E.edge G.a := G.trace_eq S.left
theorem at_right : D.edge S.v = G.E.edge G.b := G.trace_eq S.right

theorem small : S.r ≤ 1/100 := S.sm.le.trans S.sm.tiny

theorem old_left : S.u ≤ 2*S.r := by
  obtain ⟨_,t,ht,away⟩ := G.broad S.mesh S.rp S.sm
  exact (G.old_near S.mesh (G.trace_limits S.left).2 (by rw [S.at_left];exact G.on_left)).resolve_right
    (by linarith only [S.small,away.2,(S.limits ht).1])

theorem old_right : 2*π-S.v ≤ 2*S.r := by
  obtain ⟨_,t,ht,away⟩ := G.broad S.mesh S.rp S.sm
  exact (G.old_near S.mesh (G.trace_limits S.right).2 (by rw [S.at_right];exact G.on_right)).resolve_left
    (by linarith only [S.small,away.1,(S.limits ht).2])

theorem full {x : ℝ} (hx : x ∈ Ioo S.u S.v) : x ∈ Ioo 0 (2*π) :=
  ⟨S.un.trans_lt hx.1,hx.2.trans_le S.vt⟩

theorem central {x : ℝ} (hx : 1/2 ≤ distEnd x) : x ∈ Ioo S.u S.v := by
  obtain ⟨l,r⟩ := le_min_iff.mp hx
  constructor <;> linarith only [l,r,S.old_left,S.old_right,S.small]

def pull (S : Splice G) (x : ℝ) : ℝ :=
  by
  classical
  exact if hx : x ∈ Ioo S.u S.v then (G.trace_image S.left S.right hx).choose else G.a

theorem surj {x : ℝ} (hx : x ∈ Ioo S.u S.v) : x ∈ G.pos '' Ioo G.a G.b :=
  G.trace_image S.left S.right hx

theorem back {x : ℝ} (hx : x ∈ Ioo S.u S.v) : G.pos (S.pull x) = x :=
  by rw [pull,dite_eq_left hx];exact (G.trace_image S.left S.right hx).choose_spec.2

theorem inside {x : ℝ} (hx : x ∈ Ioo S.u S.v) : S.pull x ∈ Ioo G.a G.b :=
  by rw [pull,dite_eq_left hx];exact (G.trace_image S.left S.right hx).choose_spec.1

theorem coincide {x : ℝ} (hx : x ∈ Ioo S.u S.v) : G.E.edge (S.pull x) = D.edge x := by
  exact (G.agree (S.inside hx)).symm.trans (congrArg D.edge (S.back hx))

theorem off {x : ℝ} (hx : x ∈ Ioo S.u S.v) : D.edge x ∉ tile p := by
  rw [← S.coincide hx]
  exact G.free (S.inside hx)

theorem increasing : StrictMonoOn S.pull (Ioo S.u S.v) := by
  intro x hx y hy lt
  by_contra! le
  have cmp := S.mono.monotoneOn (S.inside hy) (S.inside hx) le
  rw [S.back hy,S.back hx] at cmp
  exact lt.not_ge cmp

end Splice
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

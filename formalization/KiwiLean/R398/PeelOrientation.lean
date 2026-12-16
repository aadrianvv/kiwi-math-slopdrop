import KiwiLean.R398.PeelGap

/-!
# The boundary correspondence has positive orientation

An injective continuous real map on an interval is monotone in one
of the two directions. Two good angular anchors on the same side of
the cut exclude the decreasing direction. No orientation convention
for the physical polygon needs to be imposed on the two charts.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p) {r h : ℝ}

theorem anchor (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h)
    {s m : ℝ} (mm : m = 0 ∨ m = 2*π) (low : 1/4 ≤ s) (top : s+h ≤ 2*π-1/4)
    (after : G.a ≤ s+m) (before : s+h+m ≤ G.a+2*π) :
    ∃ t ∈ Ioo G.a G.b, t ∈ Icc (s+m) (s+h+m) ∧ |G.pos t - s| ≤ 1/16 := by
  obtain ⟨u,hu,near⟩ := (G.move mesh rp sm).good sm s
  have turn : direction (u+m) = direction u := by
    rcases mm with rfl|rfl
    · rw [add_zero]
    · exact Boundary.periodic u
  change dist (D.change G.E (direction u)) (direction u) ≤ h at near
  rw [← turn] at near
  have mem : u+m ∈ Icc G.a (G.a+2*π) :=
    ⟨after.trans (add_le_add_left hu.1 _),(add_le_add_left hu.2 _).trans before⟩
  have ht : u+m ∈ Ioo G.a G.b := by
    apply (G.kept (u+m) mem).mp
    intro hit
    have d := dist_triangle (direction (u+m)) (D.change G.E (direction (u+m))) 1
    rw [dist_comm (direction (u+m)) (D.change G.E (direction (u+m)))] at d
    have cmp : dist (direction u) (direction 0) ≤ 2*h := by
      rw [at_zero,← turn]
      linarith only [d,near,G.on_tile mesh hit,sm.le]
    have close := no_wrap (u := 1/4) (a := 0) (b := u) (by norm_num)
      (by rw [abs_le];constructor <;> linarith only [low,top,hu.1,hu.2,two_le_pi])
      (by linarith only [cmp,sm.tiny])
    linarith only [(abs_le.mp close).2,hu.1,low]
  rw [G.direction_eq ht,turn] at near
  have range := G.bounds ht
  have close := no_wrap (u := 1/8) (a := u) (b := G.pos (u+m)) (by norm_num)
    (by rw [abs_le];constructor <;> linarith only [low,top,hu.1,hu.2,range.1,range.2])
    (by linarith only [near,sm.tiny])
  refine ⟨u+m,ht,⟨add_le_add_left hu.1 _,add_le_add_left hu.2 _⟩,?_⟩
  rw [abs_le]
  constructor <;> linarith only [hu.1,hu.2,(abs_le.mp close).1,(abs_le.mp close).2,sm.tiny]

theorem orientation (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) :
    StrictMonoOn G.pos (Ioo G.a G.b) := by
  refine (G.cont.strictMonoOn_of_injOn_Ioo G.ab G.injective).resolve_right ?_
  intro anti
  have pair {s m : ℝ} (mm : m = 0 ∨ m = 2*π) (low : 1/4 ≤ s)
      (top : s+1/2+h ≤ 2*π-1/4)
      (after : G.a ≤ s+m) (before : s+1/2+h+m ≤ G.a+2*π) : False := by
    obtain ⟨x,hx,cx,nearx⟩ := G.anchor mesh rp sm mm low (by linarith only [top])
      after (by linarith only [before])
    obtain ⟨y,hy,cy,neary⟩ := G.anchor mesh rp sm mm (by linarith only [low]) top
      (by linarith only [after]) before
    have inv := anti hx hy (by linarith only [cx.2,cy.1,sm.tiny])
    linarith only [inv,(abs_le.mp nearx).2,(abs_le.mp neary).1]
  rcases le_total G.a π with early|late
  · exact pair (s := 2*π-1) (m := 0) (Or.inl rfl) (by linarith only [two_le_pi])
      (by linarith only [sm.tiny]) (by linarith only [early,two_le_pi])
      (by linarith only [G.low,sm.tiny])
  · exact pair (s := 1/2) (m := 2*π) (Or.inr rfl) (by norm_num)
      (by linarith only [sm.tiny,two_le_pi]) (by linarith only [G.high])
      (by linarith only [late,sm.tiny,two_le_pi])

end Gap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

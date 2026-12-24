import KiwiLean.R398.PeelSplice

/-!
# The two genuine new tips

On a black reveal the replacement interval lies at the end of the
new turn. On a white reveal it lies at the beginning. On the retained
interval all other vertices share the same affine change of origin.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p)

def pivot (c : Bool) := if c then G.b else G.a
def shift (c : Bool) := if c then G.b-2*π else G.a
def next (c : Bool) := G.E.repoint (G.pivot c)

theorem shift_le (c : Bool) : G.shift c ≤ G.a := by
  cases c <;> simp only [shift,Bool.false_eq_true,↓reduceIte] <;> linarith only [G.short]

theorem shift_top (c : Bool) : G.b-G.shift c ≤ 2*π := by
  cases c <;> simp only [shift,Bool.false_eq_true,↓reduceIte] <;> linarith only [G.short]

theorem pivot_hit (c : Bool) : G.E.edge (G.pivot c) ∈ tile p := by
  cases c
  · exact G.on_left
  · exact G.on_right

theorem new_edge (c : Bool) (t : ℝ) : (G.next c).edge (t-G.shift c) = G.E.edge t := by
  rw [next,G.E.repoint_edge]
  cases c
  · change G.E.edge (G.a+(t-G.a)) = G.E.edge t
    rw [add_sub_cancel]
  · change G.E.edge (G.b+(t-(G.b-2*π))) = G.E.edge t
    rw [show G.b+(t-(G.b-2*π)) = t+2*π by ring,G.E.edge_periodic]

theorem new_range (c : Bool) {t : ℝ} (ht : t ∈ Ioo G.a G.b) : t-G.shift c ∈ Ioo 0 (2*π) :=
  ⟨sub_pos.mpr ((G.shift_le c).trans_lt ht.1),
    (sub_lt_sub_right ht.2 _).trans_le (G.shift_top c)⟩

theorem new_offset (c : Bool) {t : ℝ} (ht : t ∈ Ioo G.a G.b) :
    (G.next c).offset (G.E.edge t) = t-G.shift c := by
  rw [← G.new_edge c t,(G.next c).offset_edge (Ioo_subset_Ioc_self (G.new_range c ht))]

theorem signed_sum {r h : ℝ} (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) (c : Bool) :
    G.b - G.shift c + D.step (G.next c) = 2*π + D.step (G.next true) := by
  have eq : D.step (G.next false) - D.step (G.next true) = G.a+2*π-G.b :=
    G.signed_size mesh rp sm
  cases c
  · change G.b-G.a + _ = _
    linarith only [eq]
  · change G.b-(G.b-2*π) + _ = _
    ring

theorem physical_lift (c : Bool) (s : ℝ) :
    D.physical (G.next c) s = G.E.edge (G.b+s-D.step (G.next true)) := by
  have eq : direction (G.b+s-D.step (G.next true)) = direction s := by
    have nonzero : direction (D.step (G.next true)) ≠ 0 :=
      norm_ne_zero_iff.mp ((Boundary.unit _).trans_ne one_ne_zero)
    apply mul_right_cancel₀ nonzero
    have add (x y : ℝ) : direction (x+y) = direction x * direction y := ray_add x y
    rw [← add,sub_add_cancel,show direction (D.step (G.next true)) = direction G.b from
      G.step_direction G.b,← add,add_comm]
  change G.E.map (D.d * direction s) = _
  rw [Pointed.edge,eq,G.axis]

theorem tile_signed {r h : ℝ} (mesh : D.Mesh r) (rp : 0 ≤ r) (sm : Small r h) (c : Bool)
    {s : ℝ} (hs : s ∈ Ioc (-π) π) (hit : D.physical (G.next c) s ∈ tile p) :
    D.step (G.next true) ≤ s := by
  by_contra! before
  rw [G.physical_lift] at hit
  apply G.free _ hit
  have left : |D.step (G.next false)| ≤ 24*h := G.signed mesh rp sm G.on_left
  have eq : D.step (G.next false) - D.step (G.next true) = G.a+2*π-G.b :=
    G.signed_size mesh rp sm
  exact ⟨by linarith only [eq,hs.1,(abs_le.mp left).2,sm.tiny,two_le_pi],
    by linarith only [before]⟩

end Gap

namespace Splice

variable {V : Set Site} {p : Site} {D : Pointed V} {G : Gap D p} (S : Splice G)

def exchange (c : Bool) : Exchange D (G.next c) p :=
  G.exchange S.mesh S.rp S.sm (G.pivot_hit c)

def carry (c : Bool) (x : ℝ) := S.pull x - G.shift c

theorem carry_range (c : Bool) {x : ℝ} (hx : x ∈ Ioo S.u S.v) :
    S.carry c x ∈ Ioo 0 (2*π) := G.new_range c (S.inside hx)

theorem carry_same (c : Bool) {x : ℝ} (hx : x ∈ Ioo S.u S.v) :
    (G.next c).edge (S.carry c x) = D.edge x :=
  (G.new_edge c _).trans (S.coincide hx)

theorem carry_mono (c : Bool) : StrictMonoOn (S.carry c) (Ioo S.u S.v) :=
  fun _ hx _ hy lt => sub_lt_sub_right (S.increasing hx hy lt) _

end Splice
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

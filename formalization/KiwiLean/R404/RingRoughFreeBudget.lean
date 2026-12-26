import KiwiLean.R404.RingRoughFreeGap

/-! Uniform critical terminal control in a fixed scaled
rectangle. The estimate is simultaneous over all terminal segments
whose distance is at least half the integer dilation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {D P Q : Rect} {n m : ℕ} {ε : ℝ}

def loss (D P Q : Rect) (r : ℕ) :=
  {u : Config | ∃ b : Bool, ¬ (across (D.sites ∩ {z | u z = b})
      (P.grow r).sites (Q.grow r).sites ↔ across (D.sites ∩ {z | u z = b}) P.sites Q.sites)}

theorem small_of_inside (pin : P.inside D) {R C : ℝ} (rp : 0 < R)
    (bound : D.smallAt R C) : P.smallAt R C := by
  obtain ⟨a,b,c,d⟩ := pin
  exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub (Int.cast_le.mpr b) (Int.cast_le.mpr a)) rp.le) bound.1,
    lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub (Int.cast_le.mpr d) (Int.cast_le.mpr c)) rp.le) bound.2⟩

def Cheap (D : Rect) (n m : ℕ) (ε : ℝ) :=
  ∀ P Q : Rect, P.inside (stretch D n) → Q.inside (stretch D n) → Active P → Active Q →
    (∀ x ∈ P.sites, ∀ y ∈ Q.sites, n ≤ 2*latticeDist x y) →
    mass (loss (stretch D n) P Q (cellsAt (meshRadius n) (1/(m:ℝ)))) ≤ ε

theorem cheap (D : Rect) (ep : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop, Cheap D n m ε := by
  obtain ⟨A,big⟩ := exists_nat_gt
    (max ((D.xhi:ℝ)-D.xlo) ((D.yhi:ℝ)-D.ylo)+1)
  rw [← lt_sub_iff_add_lt,max_lt_iff] at big
  filter_upwards [physical_rectangle_ports meshRadius mesh_pos mesh_big A
    (by norm_num : (0:ℝ) < 1/10) ep] with m budget
  filter_upwards [budget,(stretch_rate D).bounded big.1 big.2,eventually_gt_atTop (0:ℕ)]
    with n pay size pos P Q a b c d far
  refine (pay _ _ _ a b c.1 c.2 d.1 d.2 (small_of_inside a (mesh_pos n) size)
    (small_of_inside b (mesh_pos n) size) ?_).le
  intro x hx y hy
  have cmp : (n:ℝ) ≤ 2*latticeDist x y := by exact_mod_cast far x hx y hy
  have np : (1:ℝ) ≤ n := by exact_mod_cast pos
  rw [lt_div_iff₀ (mesh_pos n)]
  unfold meshRadius
  linarith

theorem loss_sub {A B : Rect} {r : ℕ} (p : P.sites ⊆ (A.grow r).sites)
    (q : Q.sites ⊆ (B.grow r).sites) (D : Rect) (b : Bool) :
    {u : Config | across (D.sites ∩ {z | u z = b}) P.sites Q.sites} \
      {u : Config | across (D.sites ∩ {z | u z = b}) A.sites B.sites} ⊆ loss D A B r := by
  rintro ω ⟨⟨x,hx,y,hy,w⟩,no⟩
  exact ⟨b,fun h => no (h.mp ⟨x,p hx,y,q hy,w⟩)⟩

#print axioms cheap

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

import KiwiLean.R404.RingRoughExactSnapshot

/-! On one finite family, choose a common denominator once.
Each rational window then consists exactly of scalar multiples of
a single integer rectangle at every sufficiently large mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def stretch (D : Rect) : Tile := fun n =>
  ⟨D.xlo*n,D.xhi*n,D.ylo*n,D.yhi*n⟩

def zoom (d n : ℕ) := (index n + 1)/d

theorem zoom_high {d : ℕ} (dp : 0 < d) : Tendsto (zoom d) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [index_high.eventually (eventually_ge_atTop (b*d))] with n big
  exact (Nat.le_div_iff_mul_le dp).mpr (big.trans (Nat.le_succ _))

theorem resolve_axis (q : ℚ) : ∀ᶠ j : ℕ in atTop, ∃ t : ℤ,
    ∀ᶠ n in atTop, ⌊(q:ℝ)*meshRadius (index n)⌋ = t*zoom j.factorial n := by
  filter_upwards [eventually_ge_atTop q.den] with j big
  obtain ⟨k,eq⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero q.den_ne_zero) big
  have num : (q:ℝ)*q.den = q.num := by
    have r := (div_eq_iff (show (q.den:ℚ) ≠ 0 by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)
    exact_mod_cast r.symm
  refine ⟨q.num*k,?_⟩
  filter_upwards [clears (Nat.factorial_pos j)] with n div
  have id : j.factorial * zoom j.factorial n = index n + 1 := Nat.mul_div_cancel' div
  have base : meshRadius (index n) = (q.den:ℝ)*k*zoom j.factorial n := by
    unfold meshRadius
    exact_mod_cast ((congrArg (fun x => x*zoom j.factorial n) eq).symm.trans id).symm
  rw [base,← mul_assoc,← mul_assoc,num]
  exact_mod_cast Int.floor_intCast ((q.num*k)*zoom j.factorial n)

theorem resolve (w : RationalWindow) : ∀ᶠ j : ℕ in atTop, ∃ D : Rect,
    tile w =ᶠ[atTop] (stretch D ∘ zoom j.factorial) := by
  filter_upwards [resolve_axis w.l,resolve_axis w.r,resolve_axis w.b,resolve_axis w.t]
    with j l r b t
  obtain ⟨xl,el⟩ := l
  obtain ⟨xh,eh⟩ := r
  obtain ⟨yl,fl⟩ := b
  obtain ⟨yh,fh⟩ := t
  refine ⟨⟨xl,xh,yl,yh⟩,?_⟩
  filter_upwards [el,eh,fl,fh] with n a b c d
  simp only [tile,Function.comp_apply,RationalWindow.tile,RationalWindow.real,drawn,baseLine,stretch,a,b,c,d]

#print axioms resolve
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

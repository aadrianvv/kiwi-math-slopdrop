import KiwiLean.R404.RingRoughRailTip

/-! None of the new gate faces coincides with an old level for all
sufficiently fine gate resolutions. This is a joint statement over
the entire row, before the final mesh limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Plan
variable {A : Banks} {w : Seam.Window} {p q : Tile} (D : Plan A w p q) {m : ℕ}

theorem patch_rate (i : D.Label m) : Rated (D.patch m i) := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  have x := D.xrate i
  have y := D.yrate i
  have r := radius_slope m
  exact ⟨⟨_,(x.minus r).add (-1)⟩,⟨_,x.plus r⟩,⟨_,(y.minus r).add (-1)⟩,⟨_,y.plus r⟩⟩

theorem transverse (i : D.Label m) {f : Level} (hf : f ∈ yends (D.patch m i))
    {x : ℝ} (h : x ∈ grades (kit A w p q)) : grade f ≠ x := by
  have y := D.yrate i
  have r := radius_slope m
  simp only [yends,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl
  · have eq : grade (fun n => (D.patch m i n).ylo-1) = D.height i-1/(m:ℝ)^9 :=
      ((y.minus r).add (-1)).grade_eq
    have ne := D.off x h ((i.2.val:ℚ)*(1/(m:ℚ)^9)-1/(m:ℚ)^9)
    push_cast at ne
    rw [eq]
    simpa [height,sub_eq_add_neg,add_assoc] using ne
  have eq : grade (fun n => (D.patch m i n).yhi) = D.height i+1/(m:ℝ)^9 := (y.plus r).grade_eq
  have ne := D.off x h ((i.2.val:ℚ)*(1/(m:ℚ)^9)+1/(m:ℚ)^9)
  push_cast at ne
  rw [eq]
  simpa [height,add_assoc] using ne

def Fresh (m : ℕ) :=
  ∀ i : D.Label m, ∀ f ∈ xends (D.patch m i),
    grade f ∉ insert D.l (insert D.u (grades (kit A w p q)))

theorem fresh : ∀ᶠ m in atTop, D.Fresh m := by
  let G := insert D.l (insert D.u (grades (kit A w p q)))
  have inv : Tendsto (fun m : ℕ => 1/(m:ℝ)^9) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 9
    simpa only [Function.comp_apply,one_div,inv_pow,zero_pow (by decide : 9 ≠ 0)] using h
  have off (a x : ℝ) : ∀ᶠ m : ℕ in atTop, a-1/(m:ℝ)^9 ≠ x ∧ a+1/(m:ℝ)^9 ≠ x := by
    by_cases same : a = x
    · subst x
      filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
      have pos : 0 < 1/(m:ℝ)^9 := by positivity
      constructor <;> linarith
    have pos := inv.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr same))
    filter_upwards [pos] with m small
    rcases lt_abs.mp small with gt|gt <;> constructor <;>
      linarith only [gt,show 0 ≤ 1/(m:ℝ)^9 by positivity]
  have clear (a : ℝ) := (eventually_all_finset G).mpr (fun x _ => off a x)
  filter_upwards [clear D.l,clear D.u] with m low high i f hf
  intro hit
  have both : D.acrossAt i-1/(m:ℝ)^9 ≠ grade f ∧ D.acrossAt i+1/(m:ℝ)^9 ≠ grade f := by
    unfold acrossAt
    split
    · exact low _ hit
    exact high _ hit
  have x := D.xrate i
  have r := radius_slope m
  simp only [xends,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl
  · exact both.1 ((x.minus r).add (-1)).grade_eq.symm
  exact both.2 (x.plus r).grade_eq.symm

#print axioms fresh
#print axioms transverse
end Banks.Plan
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

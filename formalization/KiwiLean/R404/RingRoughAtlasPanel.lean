import KiwiLean.R404.RingRoughAtlas

/-! Any buffered moving panel admits one selection of squares
simultaneously for all three entries on the two meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def atlas (n : ℕ) := (atlas_exists n).choose
abbrev Palette (n : ℕ) := Fin 3 → Set ↥(atlas n)

def atlasPanel {n : ℕ} (T : Palette n) (N : ℝ) : PathPanel :=
  fun i => {x | ∃ p ∈ T i, nativeAxes (scaled N x) ∈ ball p.val.1 p.val.2}

theorem atlas_squeeze {h B : ℝ} {n : ℕ} (big : B ≤ n) (fine : panelStep n ≤ h)
    {N M : ℝ} {S T : PathPanel} (bound : inBox B N S) (room : panelRoom h N M S T) :
    ∃ U : Palette n, S ≤ atlasPanel U N ∧ atlasPanel U M ≤ T := by
  obtain ⟨_,cover,small⟩ := (atlas_exists n).choose_spec
  let U : Palette n := fun i =>
    {p | ∃ x ∈ S i, nativeAxes (scaled N x) ∈ ball p.val.1 p.val.2}
  refine ⟨U,?_,?_⟩
  · intro i x hx
    obtain ⟨p,hp,near⟩ := mem_iUnion₂.mp (cover
      (mem_closedBall_zero_iff.mpr ((bound i x hx).trans big)))
    have mem : nativeAxes (scaled N x) ∈ ball p.1 p.2 := by rw [← flat_center];exact near
    exact ⟨⟨p,hp⟩,⟨x,hx,mem⟩,mem⟩
  rintro i y ⟨p,⟨x,hx,near⟩,mem⟩
  refine room i x hx y (lt_of_lt_of_le (small p.val p.property _ _ ?_ ?_) fine)
  · rw [flat_center]; exact mem
  rw [flat_center]; exact near

def atlasClean (n i : ℕ) : Prop :=
  ∀ p : atlas n, panelStep i < |dist (0:ℝ × ℝ) p.val.1 - p.val.2|

theorem atlas_clear (n : ℕ) : ∀ᶠ i in atTop, atlasClean n i := by
  apply eventually_all.mpr
  intro p
  let z := p.val.1
  let r := p.val.2
  have off (a : Bool) : |(0:ℝ) - (if a then z.1 else z.2)| ≠ r := by
    obtain ⟨_,lo,hi⟩ := (atlas_exists n).choose_spec.1.2 a p.val p.property p.val p.property
    generalize h : (if a then z.1 else z.2) = x
    intro eq
    rcases le_total 0 (0-x) with pos | neg
    · rw [abs_of_nonneg pos] at eq
      apply hi
      refine ⟨0,?_⟩
      change ((0:ℚ):ℝ) = (if a then z.1 else z.2) + r
      rw [h,Rat.cast_zero];linarith
    rw [abs_of_nonpos neg] at eq
    apply lo
    refine ⟨0,?_⟩
    change ((0:ℚ):ℝ) = (if a then z.1 else z.2) - r
    rw [h,Rat.cast_zero];linarith
  have ne : dist (0:ℝ × ℝ) z ≠ r := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |0-z.1| |0-z.2| ≠ r
    rcases max_choice |0-z.1| |0-z.2| with h | h <;> rw [h]
    · exact off true
    exact off false
  exact panel_step_small.eventually
    ((eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr ne))).filter_mono nhdsWithin_le_nhds)

#print axioms atlas_squeeze
#print axioms atlas_clear
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms

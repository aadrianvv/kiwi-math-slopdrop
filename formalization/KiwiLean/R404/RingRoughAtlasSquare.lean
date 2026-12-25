import KiwiLean.R404.RingRoughAtlasPanel

/-! A generic atlas has constant membership on sufficiently small
central squares. This uses the exact axial norm, including the last
layer of the rounded square. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def atlasHit {n : ℕ} (T : Palette n) (j : Fin 3) : Prop :=
  ∃ p ∈ T j, (0:ℝ × ℝ) ∈ ball p.val.1 p.val.2

theorem atlas_constant {n i : ℕ} (clear : atlasClean n i)
    (T : Palette n) {N : ℝ} (np : 0 < N) (j : Fin 3) {x : Site}
    (hx : x ∈ boxAround 0 ⌊panelStep i * N⌋₊) :
    x ∈ atlasPanel T N j ↔ atlasHit T j := by
  let z := nativeAxes (scaled N x)
  have near : dist z 0 ≤ panelStep i := by
    rw [dist_zero_right]
    exact (center_in_hole np (panel_step_pos i).le x).mpr hx
  refine exists_congr fun p => and_congr_right fun _ => ?_
  change dist z p.val.1 < p.val.2 ↔ dist 0 p.val.1 < p.val.2
  have a := dist_triangle z 0 p.val.1
  have b := dist_triangle 0 z p.val.1
  rw [dist_comm 0 z] at b
  rcases lt_abs.mp (clear p) with l | l
  · exact iff_of_false (by linarith only [l,near,b]) (by linarith only [l,panel_step_pos i])
  exact iff_of_true (by linarith only [l,near,a]) (by linarith only [l,panel_step_pos i])

def atlasPath {n : ℕ} (i : ℕ) (T : Palette n) (b : Bool) (N : ℝ) : Set Config :=
  let S := atlasPanel T N
  {ω | across (openSites (square ⌊panelStep i*N⌋₊ b ω) ∩ S 0) (S 1) (S 2)}

theorem atlas_measurable {n : ℕ} (i : ℕ) (T : Palette n) (b : Bool) {N : ℝ} (np : 0 < N) :
    MeasurableSet (atlasPath i T b N) := by
  let S := atlasPanel T N
  have fin (D : Rect) : D.sites.Finite := by
    apply ((Set.finite_Icc D.xlo D.xhi).prod (Set.finite_Icc D.ylo D.yhi)).subset
    rintro z ⟨a,c,d,e⟩; exact ⟨⟨a,c⟩,⟨d,e⟩⟩
  have bounded : (S 0).Finite := by
    refine ((T 0).toFinite.biUnion fun p _ => fin (pixelRect N p.val)).subset ?_
    rintro x ⟨p,hp,mem⟩
    exact mem_iUnion₂.mpr ⟨p,hp,(pixelRect_exact np _ _).mp mem⟩
  apply ReadsColors.measurableSet _ bounded
  intro ω ν eq
  have same : openSites (square ⌊panelStep i*N⌋₊ b ω) ∩ S 0 =
      openSites (square ⌊panelStep i*N⌋₊ b ν) ∩ S 0 := by
    ext x
    by_cases inS : x ∈ S 0
    · simp [openSites,square,eq inS]
    simp [inS]
  exact iff_of_eq (congrArg (fun U => across U (S 1) (S 2)) same)

#print axioms atlas_constant
#print axioms atlas_measurable
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms

import KiwiLean.R398.ArmShield
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The mesoscopic weight is supported on reaching the inner disk

If the wired set stays away, even deleting all its neighbors leaves a
large digital disk around the origin. Its conformal radius alone forces
the logarithmic test to vanish. No arm exponent estimate is used.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory Metric Real
noncomputable section

structure Window (h : ℝ → ℝ) : Prop where
  bounds : ∀ t, h t ∈ Icc (0:ℝ) 1
  left : ∀ t ≤ -1, h t = 0

def sample (h : ℝ → ℝ) (ℓ : ℝ) (U : Set Site) (ω : Config) : ℝ :=
  if 0 < radius (core U ω) then h (log (ℓ/radius (core U ω))) else 0

def smooth (h : ℝ → ℝ) (ℓ : ℝ) (U : Set Site) : ℝ :=
  ∫ ω, sample h ℓ U ω ∂siteLaw critical

theorem sample_measurable (h : ℝ → ℝ) (ℓ : ℝ) {U : Set Site} (fin : U.Finite) :
    Measurable (sample h ℓ U) := by
  apply finite_local_measurable fin
  intro ω ν he
  unfold sample
  rw [core_local he]

theorem Window.sample_bounds {h : ℝ → ℝ} (win : Window h) (ℓ : ℝ) (U : Set Site) (ω : Config) :
    sample h ℓ U ω ∈ Icc (0:ℝ) 1 := by
  unfold sample
  split
  · exact win.bounds _
  · exact ⟨le_rfl,zero_le_one⟩

theorem Window.integrable {h : ℝ → ℝ} (win : Window h) (ℓ : ℝ) {U : Set Site}
    (fin : U.Finite) (μ : Measure Config) [IsFiniteMeasure μ] : Integrable (sample h ℓ U) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (sample_measurable h ℓ fin).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (win.sample_bounds ℓ U ω).1]
  exact (win.sample_bounds ℓ U ω).2

theorem tileRegion_mono {A D : Set Site} (sub : A ⊆ D) : tileRegion A ⊆ tileRegion D :=
  interior_mono (iUnion₂_mono' fun s hs => ⟨s,sub hs,Subset.rfl⟩)

theorem tileRegion_bound {U : Set Site} (fin : U.Finite) :
    ∃ R : ℝ, tileRegion U ⊆ closedBall (0:ℂ) R := by
  obtain ⟨r,h⟩ := (fin.image euclideanRadius).bddAbove
  have sub : U ⊆ disk r := fun s hs => h (mem_image_of_mem _ hs)
  exact ⟨r+1,(tileRegion_mono sub).trans (disk_outer r)⟩

theorem retained {L : ℝ} (lp : 1 ≤ L) {U : Set Site} {ω : Config} (far : ω ∉ reach U L) :
    disk (L-1) ⊆ core U ω := by
  have clean {x : Site} (le : euclideanRadius x ≤ L) : x ∉ wired U ω := fun h => far ⟨x,h,le⟩
  have sub : disk (L-1) ⊆ residual U ω := by
    intro x hx
    change euclideanRadius x ≤ L-1 at hx
    exact ⟨clean (by linarith),fun _ e => clean (by linarith [adjacent_euclideanRadius_le e])⟩
  exact fun _ hx => (disk_walk (sub_nonneg.mpr lp) hx).mono sub

theorem retained_radius {L : ℝ} (lp : 2 < L) {U : Set Site} (fin : U.Finite)
    {ω : Config} (far : ω ∉ reach U L) : L-2 ≤ radius (core U ω) := by
  have p : 1 < L-1 := by linarith
  have sub := tileRegion_mono (retained (show 1 ≤ L by linarith) far)
  have zero := disk_inner (L-1) (mem_ball_self (sub_pos.mpr p))
  obtain ⟨R,b⟩ := tileRegion_bound (fin.subset (core_subset U ω))
  rw [show L-2 = L-1-1 by ring]
  exact (radius_disk p).1.trans (crad_mono zero sub b)

theorem Window.vanish {h : ℝ → ℝ} (win : Window h) {ℓ : ℝ} (lp : 1 ≤ ℓ)
    {U : Set Site} (fin : U.Finite) {ω : Config} (far : ω ∉ reach U (100*ℓ)) :
    sample h ℓ U ω = 0 := by
  have bound := retained_radius (by linarith : 2 < 100*ℓ) fin far
  have pos : 0 < radius (core U ω) := by linarith
  rw [sample,ite_eq_left pos]
  apply win.left
  apply (log_le_iff_le_exp (div_pos (zero_lt_one.trans_le lp) pos)).mpr
  rw [exp_neg,← one_div]
  apply (div_le_div_iff₀ pos (exp_pos _)).mpr
  linarith [mul_le_mul_of_nonneg_left exp_one_lt_d9.le (zero_le_one.trans lp)]

theorem Agreement.sample_eq {U V : Set Site} {ω ν : Config} (agree : Agreement U V ω ν)
    (h : ℝ → ℝ) (ℓ : ℝ) : sample h ℓ U ω = sample h ℓ V ν := by
  unfold sample
  rw [agree.events.2]

end
end KiwiLean.R398.Arm

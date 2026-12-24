import KiwiLean.R404.TriangularPlanarEdges
import KiwiLean.R404.TriangularShell
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean disks in the equilateral embedding of the triangular lattice.
The one-arm event uses the actual origin cluster. A first exit is localized
to a width-one annulus; the norm is not the max norm in lattice coordinates. -/

open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace KiwiLean.R404.Triangular

def equilateral (s : Site) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(s.1 : ℝ) + (s.2 : ℝ) / 2, Real.sqrt 3 * (s.2 : ℝ) / 2]

def euclideanRadius (s : Site) : ℝ := ‖equilateral s‖

theorem equilateral_add (s t : Site) : equilateral (s+t) = equilateral s + equilateral t := by
  ext i
  fin_cases i <;> simp [equilateral,Int.cast_add] <;> ring

theorem euclideanRadius_zero : euclideanRadius 0 = 0 := by
  have h : equilateral 0 = 0 := by
    ext i
    fin_cases i <;> simp [equilateral]
  simp [euclideanRadius,h]

theorem euclideanRadius_sq (s : Site) :
    euclideanRadius s ^ 2 = (s.1 : ℝ)^2 + (s.1 : ℝ) * (s.2 : ℝ) + (s.2 : ℝ)^2 := by
  rw [euclideanRadius, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [equilateral, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linear_combination ((s.2 : ℝ)^2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

theorem euclideanRadius_unit (d : UnitDir) : euclideanRadius (unitStep d) = 1 := by
  have h := euclideanRadius_sq (unitStep d)
  have he : euclideanRadius (unitStep d) ^ 2 = 1 := by cases d <;> norm_num [unitStep] at h ⊢ <;> exact h
  have hn : 0 ≤ euclideanRadius (unitStep d) := norm_nonneg _
  nlinarith

theorem adjacent_euclideanRadius_le {s t : Site} (h : adjacent s t) :
    euclideanRadius t ≤ euclideanRadius s + 1 := by
  obtain ⟨d,h | h⟩ := adjacent_has_unit_orientation h
  · rw [h,euclideanRadius,equilateral_add]
    simpa only [euclideanRadius,show ‖equilateral (unitStep d)‖ = 1 from euclideanRadius_unit d] using
      norm_add_le (equilateral s) (equilateral (unitStep d))
  · have hd : equilateral t = equilateral s - equilateral (unitStep d) := by
      rw [h,equilateral_add,add_sub_cancel_right]
    change ‖equilateral t‖ ≤ ‖equilateral s‖ + 1
    rw [hd]
    simpa only [show ‖equilateral (unitStep d)‖ = 1 from euclideanRadius_unit d] using
      norm_sub_le (equilateral s) (equilateral (unitStep d))

theorem latticeRadius_le_twice_euclidean (s : Site) :
    (siteRadius s : ℝ) ≤ 2 * euclideanRadius s := by
  have hn : 0 ≤ euclideanRadius s := norm_nonneg _
  have hs := euclideanRadius_sq s
  have fst : |(s.1 : ℝ)| ≤ 2 * euclideanRadius s := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg ((s.1 : ℝ) + (s.2 : ℝ)),sq_nonneg (s.2 : ℝ)]
  have snd : |(s.2 : ℝ)| ≤ 2 * euclideanRadius s := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg ((s.1 : ℝ) + (s.2 : ℝ)),sq_nonneg (s.1 : ℝ)]
  have cast (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)
  simpa only [siteRadius,Nat.cast_max,cast] using max_le fst snd

theorem finite_euclideanDisk (R : ℝ) : {s : Site | euclideanRadius s < R}.Finite := by
  refine (finite_latticeBox (2*R)).subset fun s hs => ?_
  exact (latticeRadius_le_twice_euclidean s).trans (by
    linarith [show euclideanRadius s < R from hs])

namespace Walk

theorem prefix_euclidean {U : Set Site} {r : ℝ} (hr : 0 < r) {x : Site}
    (h : Walk U 0 x) :
    (euclideanRadius x < r ∧ Walk (U ∩ {y | euclideanRadius y < r}) 0 x) ∨
      ∃ y, r ≤ euclideanRadius y ∧ euclideanRadius y < r+1 ∧
        Walk (U ∩ {z | euclideanRadius z < r+1}) 0 y := by
  obtain ⟨h₀,hw⟩ := h
  induction hw with
  | refl =>
    have hlt : euclideanRadius 0 < r := euclideanRadius_zero ▸ hr
    exact Or.inl ⟨hlt, refl ⟨h₀,hlt⟩⟩
  | @tail y z _ he ih =>
    rcases ih with ⟨hy,hw⟩ | hearlier
    · by_cases hz : euclideanRadius z < r
      · exact Or.inl ⟨hz,hw.tail he.1 ⟨he.2,hz⟩⟩
      · have hb := adjacent_euclideanRadius_le he.1
        have hzr : euclideanRadius z < r+1 := hb.trans_lt (by linarith)
        have hw' : Walk (U ∩ {v | euclideanRadius v < r+1}) 0 y :=
          hw.mono (by intro v hv; exact ⟨hv.1,by exact (show euclideanRadius v < r from hv.2).trans (by linarith)⟩)
        exact Or.inr ⟨z,le_of_not_gt hz,hzr,hw'.tail he.1 ⟨he.2,hzr⟩⟩
    · exact Or.inr hearlier

end Walk

def EuclideanArm (r : ℝ) (ω : Config) : Prop :=
  ∃ x ∈ originCluster ω, r ≤ euclideanRadius x

theorem measurableSet_euclideanArm (r : ℝ) : MeasurableSet {ω | EuclideanArm r ω} := by
  have h : {ω | EuclideanArm r ω} =
      ⋃ x : {x : Site // r ≤ euclideanRadius x}, {ω | x.val ∈ originCluster ω} := by
    ext ω
    simp [EuclideanArm, and_comm]
  rw [h]
  exact MeasurableSet.iUnion fun x => measurableSet_mem_originCluster x

theorem euclideanArm_iff_bounded_first_exit {r : ℝ} (hr : 0 < r) {ω : Config} :
    EuclideanArm r ω ↔ ∃ y, r ≤ euclideanRadius y ∧ euclideanRadius y < r+1 ∧
      Walk (openSites ω ∩ {z | euclideanRadius z < r+1}) 0 y := by
  constructor
  · rintro ⟨x,hx,hxr⟩
    exact ((mem_originCluster_iff_walk.mp hx).prefix_euclidean hr).resolve_left fun h => (not_lt_of_ge hxr) h.1
  · rintro ⟨y,hy,_,hw⟩
    refine ⟨y,mem_originCluster_iff_walk.mpr (hw.mono inter_subset_left),hy⟩

theorem euclideanArm_agrees_on_finite_disk {r : ℝ} (hr : 0 < r)
    {ω ω' : Config} (h : ∀ s, euclideanRadius s < r+1 → ω s = ω' s) :
    EuclideanArm r ω ↔ EuclideanArm r ω' := by
  have he : openSites ω ∩ {z | euclideanRadius z < r+1} =
    openSites ω' ∩ {z | euclideanRadius z < r+1} := by
    ext z
    constructor
    · rintro ⟨hz,hrz⟩
      exact ⟨(h z hrz).symm.trans hz,hrz⟩
    · rintro ⟨hz,hrz⟩
      exact ⟨(h z hrz).trans hz,hrz⟩
  rw [euclideanArm_iff_bounded_first_exit hr,euclideanArm_iff_bounded_first_exit hr,he]

#print axioms euclideanRadius_sq
#print axioms finite_euclideanDisk
#print axioms euclideanArm_iff_bounded_first_exit
#print axioms euclideanArm_agrees_on_finite_disk

end KiwiLean.R404.Triangular

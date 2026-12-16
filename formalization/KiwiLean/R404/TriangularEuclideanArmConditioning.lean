import KiwiLean.R404.TriangularEuclideanMultipointCutoff
import KiwiLean.R404.TriangularCylinderHarris

/-! R404 PROOF §3: the microscopic arm at any rounded site toward
a disk about its actual continuum mark reads just the width-one
enlarged disk. As a result all sufficiently separated such arms
have exactly product probability under the varying Bernoulli law. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

theorem equilateral_sub_eq (x y : Site) : equilateral (x-y) = equilateral x - equilateral y := by
  have he := equilateral_add (x-y) y
  rw [sub_add_cancel] at he
  exact eq_sub_iff_add_eq.mpr he.symm

theorem dist_scaledEquilateral_eq {R : ℝ} (hR : 0 < R) (x y : Site) :
    dist (scaledEquilateral R x) (scaledEquilateral R y) = euclideanRadius (x-y)/R := by
  rw [scaledEquilateral,scaledEquilateral,dist_eq_norm,← smul_sub,← equilateral_sub_eq,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),div_eq_inv_mul]
  rfl

theorem norm_scaledEquilateral_eq {R : ℝ} (hR : 0 < R) (x : Site) :
    ‖scaledEquilateral R x‖ = euclideanRadius x/R := by
  rw [scaledEquilateral,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),
    div_eq_inv_mul]
  rfl

theorem euclideanRadius_sub_of_adjacent {x y : Site} (h : adjacent x y) :
    euclideanRadius (y-x) = 1 := by
  obtain ⟨d,h | h⟩ := adjacent_has_unit_orientation h
  · rw [h,add_sub_cancel_left]
    exact euclideanRadius_unit d
  · have he : y - (y+unitStep d) = 0-unitStep d := by abel
    rw [h,he,euclideanRadius,equilateral_sub_eq]
    have hZ : equilateral 0 = 0 := norm_eq_zero.mp euclideanRadius_zero
    rw [hZ,zero_sub,norm_neg]
    exact euclideanRadius_unit d

theorem adjacent_dist_scaledEquilateral_le {R : ℝ} (hR : 0 < R) (z : PhysicalPlane)
    {x y : Site} (h : adjacent x y) :
    dist (scaledEquilateral R y) z ≤ dist (scaledEquilateral R x) z + R⁻¹ := by
  have ht := dist_triangle (scaledEquilateral R y) (scaledEquilateral R x) z
  rw [dist_scaledEquilateral_eq hR,euclideanRadius_sub_of_adjacent h,one_div,add_comm] at ht
  exact ht

theorem finite_locatedDisk {R : ℝ} (hR : 0 < R) (z : PhysicalPlane) (b : ℝ) :
    (locatedDisk R z b).Finite := by
  refine (finite_latticeBox (2*((b+‖z‖)*R))).subset ?_
  intro x hx
  have h := dist_triangle (scaledEquilateral R x) z (0 : PhysicalPlane)
  rw [dist_zero_right,dist_zero_right,norm_scaledEquilateral_eq hR] at h
  change dist (scaledEquilateral R x) z ≤ b at hx
  have h' : euclideanRadius x/R ≤ b+‖z‖ := h.trans (by linarith only [hx])
  have he := (div_le_iff₀ hR).mp h'
  exact (latticeRadius_le_twice_euclidean x).trans (mul_le_mul_of_nonneg_left he (by norm_num))

def locatedPointArm (R : ℝ) (x : Site) (z : PhysicalPlane) (b : ℝ) : Set Config :=
  {ω | OpenBetween ω {x} (locatedExterior R z b)}

theorem Walk.first_exit_locatedDisk {R : ℝ} (hR : 0 < R) {z : PhysicalPlane} {b : ℝ}
    {U : Set Site} {x y : Site} (h : Walk U x y) (hx : dist (scaledEquilateral R x) z < b)
    (hy : y ∈ locatedExterior R z b) :
    ∃ t ∈ locatedExterior R z b, Walk (U ∩ locatedDisk R z (b+R⁻¹)) x t := by
  obtain ⟨hxU,hp⟩ := h
  have hh : (dist (scaledEquilateral R y) z < b ∧ Walk
      (U ∩ {v | dist (scaledEquilateral R v) z < b}) x y) ∨
      ∃ t ∈ locatedExterior R z b, Walk (U ∩ locatedDisk R z (b+R⁻¹)) x t := by
    clear hy
    induction hp with
    | refl => exact Or.inl ⟨hx,Walk.refl ⟨hxU,hx⟩⟩
    | @tail a v _ he ih =>
      rcases ih with ⟨ha,haW⟩ | hearly
      · by_cases hv : dist (scaledEquilateral R v) z < b
        · exact Or.inl ⟨hv,haW.tail he.1 ⟨he.2,hv⟩⟩
        · have hb := adjacent_dist_scaledEquilateral_le hR z he.1
          have hd : v ∈ locatedDisk R z (b+R⁻¹) :=
            hb.trans (by linarith only [ha])
          have hW : Walk (U ∩ locatedDisk R z (b+R⁻¹)) x a := by
            refine haW.mono ?_
            intro t ht
            refine ⟨ht.1,?_⟩
            change dist (scaledEquilateral R t) z ≤ b+R⁻¹
            exact (show dist (scaledEquilateral R t) z < b from ht.2).le.trans
              (le_add_of_nonneg_right (inv_nonneg.mpr hR.le))
          exact Or.inr ⟨v,le_of_not_gt hv,hW.tail he.1 ⟨he.2,hd⟩⟩
      · exact Or.inr hearly
  exact hh.resolve_left (fun h => (not_lt_of_ge hy) h.1)

theorem locatedPointArm_iff_finite_walk {R : ℝ} (hR : 0 < R) {x : Site} {z : PhysicalPlane} {b : ℝ}
    (hx : dist (scaledEquilateral R x) z < b) (ω : Config) :
    ω ∈ locatedPointArm R x z b ↔
      ∃ y ∈ locatedExterior R z b, Walk (openSites ω ∩ locatedDisk R z (b+R⁻¹)) x y := by
  constructor
  · rintro ⟨a,ha,y,hy,hw⟩
    have he : a = x := Set.mem_singleton_iff.mp ha
    subst a
    exact hw.first_exit_locatedDisk hR hx hy
  · rintro ⟨y,hy,hw⟩
    exact ⟨x,Set.mem_singleton _,y,hy,hw.mono Set.inter_subset_left⟩

theorem readsColors_locatedPointArm {R : ℝ} (hR : 0 < R) {x : Site} {z : PhysicalPlane} {b : ℝ}
    (hx : dist (scaledEquilateral R x) z < b) :
    ReadsColors (locatedDisk R z (b+R⁻¹)) (locatedPointArm R x z b) := by
  intro ω ω' he
  have hU : openSites ω ∩ locatedDisk R z (b+R⁻¹) =
      openSites ω' ∩ locatedDisk R z (b+R⁻¹) := by
    ext y
    constructor
    · rintro ⟨hy,hD⟩
      exact ⟨(he hD).symm.trans hy,hD⟩
    · rintro ⟨hy,hD⟩
      exact ⟨(he hD).trans hy,hD⟩
  rw [locatedPointArm_iff_finite_walk hR hx,locatedPointArm_iff_finite_walk hR hx,hU]

theorem locatedPointArm_increasing (R : ℝ) (x : Site) (z : PhysicalPlane) (b : ℝ) :
    IncreasingColors (locatedPointArm R x z b) := by
  rintro ω ω' ⟨a,ha,y,hy,hw⟩ he
  exact ⟨a,ha,y,hy,hw.mono (show openSites ω' ⊆ openSites ω from fun i => he i)⟩

theorem measureReal_joint_locatedPointArms_eq_prod {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R b : ℝ} (hR : 0 < R) (x : ι → Site) (z : ι → PhysicalPlane)
    (hx : ∀ i, dist (scaledEquilateral R (x i)) (z i) < b)
    (hDis : Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j)) :
    (siteLaw p).real (⋂ i, locatedPointArm R (x i) (z i) b) =
      ∏ i, (siteLaw p).real (locatedPointArm R (x i) (z i) b) :=
  siteLaw_iInter_eq_prod_of_disjoint_support p (fun i => locatedDisk R (z i) (b+R⁻¹))
    (fun _ _ hij => locatedDisk_disjoint (hDis hij))
    (fun i => finite_locatedDisk hR (z i) _) (fun i => locatedPointArm R (x i) (z i) b)
    (fun i => readsColors_locatedPointArm hR (hx i))

#print axioms locatedPointArm_iff_finite_walk
#print axioms measureReal_joint_locatedPointArms_eq_prod

end KiwiLean.R404.Triangular

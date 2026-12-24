import KiwiLean.R404.PivotalPhysical

/-! # Reflection of the physical lattice and its conformal charts

Complex conjugation interchanges the two ends of each marked arc.
The reflected tile domain has exactly the same conformal radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open MeasureTheory Set Filter Metric KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped Topology ComplexConjugate

def mirror (x : Site) : Site := (x.1+x.2,-x.2)

@[simp] theorem mirror_twice (x : Site) : mirror (mirror x) = x := by simp [mirror]
@[simp] theorem mirror_zero : mirror 0 = 0 := by simp [mirror]
theorem mirror_bij : Function.Bijective mirror := Function.Involutive.bijective mirror_twice

theorem mirror_adjacent {x y : Site} (e : adjacent x y) : adjacent (mirror x) (mirror y) := by
  simp only [adjacent,mirror,abs_eq (by norm_num : (0:ℤ) ≤ 1)] at *
  omega

theorem mirror_walk {U V : Set Site} {x y : Site} (h : Walk U x y)
    (sub : MapsTo mirror U V) : Walk V (mirror x) (mirror y) :=
  ⟨sub h.1,Relation.ReflTransGen.lift mirror
    (fun _ _ e => ⟨mirror_adjacent e.1,sub e.2⟩) x y h.2⟩

theorem mirror_center (x : Site) : center (mirror x) = conj (center x) := by
  apply Complex.ext <;> simp [KiwiLean.R398.Arm.center,asComplex,equilateral,mirror] <;> ring

def reflected (U : Set Site) := mirror ⁻¹' U

theorem reflect_mem {U : Set Site} {x : Site} : mirror x ∈ reflected U ↔ x ∈ U := by
  simp [reflected]

theorem mirror_domain {U : Set Site} (dom : Domain U) : Domain (reflected U) := by
  refine ⟨dom.1.preimage mirror_bij.1.injOn,by simpa [reflected] using dom.2.1,?_,?_⟩
  · intro x hx
    simpa using mirror_walk (dom.2.2.1 (mirror x) hx)
      (show MapsTo mirror U (reflected U) from fun _ h => reflect_mem.mpr h)
  intro x hx R
  obtain ⟨y,path,big⟩ := dom.2.2.2 (mirror x) hx R
  refine ⟨mirror y,?_,?_⟩
  · simpa using mirror_walk path (show MapsTo mirror Uᶜ (reflected U)ᶜ from
      fun _ h => mt reflect_mem.mp h)
  rwa [← center_norm,mirror_center,Complex.norm_conj,center_norm]

theorem mirror_tile {x : Site} {z : ℂ} (hit : z ∈ tile x) : conj z ∈ tile (mirror x) := by
  intro y
  rw [mirror_center,Complex.dist_conj_conj,← Complex.dist_conj_conj (conj z) (center y),
    starRingEnd_self_apply,← mirror_center]
  exact hit _

theorem mirror_corner {z : ℂ} (h : Corner z) : Corner (conj z) := by
  intro x y
  obtain ⟨q,a,b,c⟩ := h (mirror x) (mirror y)
  exact ⟨mirror q,fun r => a (by rw [← r,mirror_twice]),
    fun r => b (by rw [← r,mirror_twice]),mirror_tile c⟩

def conjugate := Complex.conjCLE.toHomeomorph

theorem region (U : Set Site) : tileRegion (reflected U) = conjugate ⁻¹' tileRegion U := by
  rw [tileRegion,tileRegion,Homeomorph.preimage_interior]
  congr 1
  ext z
  change _ ↔ conj z ∈ (⋃ x ∈ U, tile x)
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨mirror x,hx,mirror_tile e⟩
  rintro ⟨x,hx,e⟩
  exact ⟨mirror x,reflect_mem.mpr hx,by simpa using mirror_tile e⟩

def both (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

theorem both_deriv {f : ℂ → ℂ} {x a : ℂ} (h : HasDerivAt f a (conj x)) :
    HasDerivAt (both f) (conj a) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at *
  have t : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_conj.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hz
  have v := (Complex.continuous_conj.tendsto _).comp (h.comp t)
  simpa [both,Function.comp_def] using v

theorem both_regular {f : ℂ → ℂ} {U : Set ℂ} (h : DiffContOnCl ℂ f U) (op : IsOpen U) :
    DiffContOnCl ℂ (both f) (conjugate ⁻¹' U) := by
  constructor
  · intro z hz
    have d := (h.1.differentiableAt (op.mem_nhds (show conj z ∈ U from hz))).hasDerivAt
    exact (both_deriv d).differentiableAt.differentiableWithinAt
  rw [← Homeomorph.preimage_closure]
  exact Complex.continuous_conj.comp_continuousOn
    (h.2.comp Complex.continuous_conj.continuousOn fun _ hz => hz)

theorem ball_conj : conjugate ⁻¹' ball (0:ℂ) 1 = ball (0:ℂ) 1 := by
  ext z
  change conj z ∈ ball (0:ℂ) 1 ↔ _
  simp [mem_ball]

def reflectedMap {U : Set Site} (D : DiskMap U) : DiskMap (reflected U) where
  map := both D.map
  project := both D.project
  zero := by simp [both,D.zero]
  regular := by simpa only [ball_conj] using both_regular D.regular isOpen_ball
  back := by rw [region];exact both_regular D.back isOpen_interior
  into := by
    intro z hz
    rw [region]
    change conj (conj (D.map (conj z))) ∈ tileRegion U
    rw [starRingEnd_self_apply]
    exact D.into (by simpa [mem_ball] using hz)
  onto := by
    intro z hz
    rw [region] at hz
    simpa [both,mem_ball] using (D.onto (show conj z ∈ _ from hz))
  left := by
    intro z hz
    simp [both,D.left (show conj z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
  right := by
    intro z hz
    rw [region,← Homeomorph.preimage_closure] at hz
    simp [both,D.right (show conj z ∈ _ from hz)]
  normalized := by
    obtain ⟨a,p,h⟩ := D.normalized
    have u : HasDerivAt D.map (a:ℂ) (conj 0) := by
      rw [map_zero,← h]
      exact D.differentiable.hasDerivAt
    exact ⟨a,p,by simpa using (both_deriv u).deriv⟩

theorem mirror_radius {U : Set Site} (D : DiskMap U) :
    radius (reflected U) = radius U := by
  have d : HasDerivAt D.map (deriv D.map 0) (conj 0) := by
    rw [map_zero]
    exact D.differentiable.hasDerivAt
  rw [← (reflectedMap D).extremal,← D.extremal]
  change ‖deriv (both D.map) 0‖ = _
  rw [(both_deriv d).deriv,Complex.norm_conj]

#print axioms mirror_domain
#print axioms mirror_radius
end KiwiLean.R404.Triangular.PivotalAngle

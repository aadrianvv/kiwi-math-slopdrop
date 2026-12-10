module

public import KiwiLean.Wave2_6FourData
public import KiwiLean.Wave2_6Extreme
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The real hull of the projected four-dimensional construction. -/

@[expose] public section
namespace KiwiLean.Wave2_6

/-- The standard inclusion of the integral chart into real four-space. -/
def realPoint4 (z : Point4) : Fin 4 → ℝ := fun j => z j

theorem realPoint4_injective : Function.Injective realPoint4 := by
  intro u v h
  funext j
  have he : (u j : ℝ) = (v j : ℝ) := congrFun h j
  exact_mod_cast he

/-- The polytope in real four-space obtained by dropping the fifth coordinate. -/
noncomputable def hull4 : Set (Fin 4 → ℝ) :=
  convexHull ℝ (realPoint4 '' (V4 : Set Point4))

theorem hull4_convex : Convex ℝ hull4 := convex_convexHull ℝ _

theorem vertex_mem_hull4 {z : Point4} (hz : z ∈ V4) : realPoint4 z ∈ hull4 :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hz)

private theorem intPoint_in_convex_box {z : Point4} (hz : realPoint4 z ∈ hull4) :
    ∀ j, -1 ≤ z j ∧ z j ≤ 2 := by
  intro j
  let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hgen : realPoint4 '' (V4 : Set _) ⊆ f ⁻¹' Set.Icc (-1) 2 := by
    rintro _ ⟨v,hv,rfl⟩
    have hb := V4_in_box v hv j
    change (-1 : ℝ) ≤ (v j : ℝ) ∧ (v j : ℝ) ≤ 2
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  have hball : f (realPoint4 z) ∈ Set.Icc (-1) 2 :=
    convexHull_min hgen ((convex_Icc (-1 : ℝ) 2).linear_preimage f) hz
  change (-1 : ℝ) ≤ (z j : ℝ) ∧ (z j : ℝ) ≤ 2 at hball
  exact ⟨by exact_mod_cast hball.1, by exact_mod_cast hball.2⟩

private theorem not_mem_hull4_of_separator (z w : Point4)
    (h : ∀ v ∈ V4, dot4 w v < dot4 w z) : realPoint4 z ∉ hull4 := by
  let f := exposingFunctional w
  have hsub : realPoint4 '' (V4 : Set Point4) ⊆ f ⁻¹' Set.Iio (f (realPoint4 z)) := by
    rintro _ ⟨v,hv,rfl⟩
    change exposingFunctional w (fun j => (v j : ℝ)) <
      exposingFunctional w (fun j => (z j : ℝ))
    rw [exposingFunctional_cast, exposingFunctional_cast]
    exact_mod_cast h v hv
  intro hz
  have hbad : f (realPoint4 z) < f (realPoint4 z) :=
    convexHull_min hsub ((convex_Iio _).linear_preimage f) hz
  exact (lt_irrefl _) hbad

private theorem intMidpoint_in_hull4 {u v z : Point4}
    (hu : u ∈ V4) (hv : v ∈ V4) (he : ∀ j, u j + v j = 2 * z j) :
    realPoint4 z ∈ hull4 := by
  have hm := hull4_convex (vertex_mem_hull4 hu) (vertex_mem_hull4 hv)
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have he' : (1/2 : ℝ) • realPoint4 u + (1/2 : ℝ) • realPoint4 v = realPoint4 z := by
    funext j
    have hj : (u j : ℝ) + (v j : ℝ) = 2 * (z j : ℝ) := by exact_mod_cast he j
    change (1/2 : ℝ) * (u j : ℝ) + (1/2 : ℝ) * (v j : ℝ) = (z j : ℝ)
    linarith only [hj]
  rwa [he'] at hm

/-- All lattice points of the real hull are its certified 37 generators and
the five midpoint witnesses. -/
theorem mem_hull4_iff (z : Point4) : realPoint4 z ∈ hull4 ↔ z ∈ V4 ∨ z ∈ E4 := by
  constructor
  · intro hz
    by_contra hn
    have hn' : z ∉ V4 ∪ E4 := fun h => hn (Finset.mem_union.mp h)
    obtain ⟨w,hw⟩ := box4_separation z (intPoint_in_convex_box hz) hn'
    exact (not_mem_hull4_of_separator z w hw) hz
  · rintro (hv | he)
    · exact vertex_mem_hull4 hv
    · obtain ⟨u,hu,v,hv,_,hmid⟩ := E4_midpoints z he
      exact intMidpoint_in_hull4 hu hv hmid

/-- The exposed generators are precisely the extreme points of the hull. -/
theorem hull4_extremePoints : hull4.extremePoints ℝ = realPoint4 '' (V4 : Set Point4) :=
  extremePoints_of_integer_exposures V4 V4_exposes

theorem realPoint4_mem_extremePoints_iff (z : Point4) :
    realPoint4 z ∈ hull4.extremePoints ℝ ↔ z ∈ V4 := by
  rw [hull4_extremePoints]
  constructor
  · rintro ⟨v,hv,hvz⟩
    exact realPoint4_injective hvz ▸ hv
  · exact Set.mem_image_of_mem realPoint4

theorem V4_disjoint_E4 : Disjoint V4 E4 := disjoint_V4_E4

/-- Exactly the five listed lattice points fail to be vertices. -/
theorem hull4_lattice_nonvertices :
    {z : Point4 | realPoint4 z ∈ hull4 ∧ realPoint4 z ∉ hull4.extremePoints ℝ} =
      (E4 : Set Point4) := by
  ext z
  change (realPoint4 z ∈ hull4 ∧ realPoint4 z ∉ hull4.extremePoints ℝ) ↔ z ∈ E4
  rw [mem_hull4_iff z, realPoint4_mem_extremePoints_iff z]
  exact ⟨fun h => h.1.resolve_left h.2, fun he =>
    ⟨Or.inr he, fun hv => Finset.disjoint_left.mp V4_disjoint_E4 hv he⟩⟩

theorem hull4_vertex_count : (hull4.extremePoints ℝ).ncard = 37 := by
  rw [hull4_extremePoints, Set.ncard_image_of_injective _ realPoint4_injective,
    Set.ncard_coe_finset, card_V4]

theorem hull4_nonvertex_count :
    {z : Point4 | realPoint4 z ∈ hull4 ∧ realPoint4 z ∉ hull4.extremePoints ℝ}.ncard = 5 := by
  rw [hull4_lattice_nonvertices, Set.ncard_coe_finset, card_E4]

#print axioms mem_hull4_iff
#print axioms hull4_vertex_count
#print axioms hull4_nonvertex_count

end KiwiLean.Wave2_6

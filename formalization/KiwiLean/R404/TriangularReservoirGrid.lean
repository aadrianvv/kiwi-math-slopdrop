import KiwiLean.R404.TriangularOutermostReduction
import KiwiLean.R404.TriangularArmIndependence
import KiwiLean.R404.TriangularReservoirRecords

/-! R404: all boxes in the deterministic 3t-spaced grid of FISHER §2
form a finite disjoint inventory. The planar exterior-envelope
condition is the only selection input needed to turn them into the
actual finite-shell exterior exploration and its proved partition. -/

noncomputable section

open Set Function MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def gridCenter (t : ℕ) (a : Site) : Site :=
  ((3*(t : ℤ))*a.1,(3*(t : ℤ))*a.2)

theorem latticeDist_gridCenter (t : ℕ) (a b : Site) :
    latticeDist (gridCenter t a) (gridCenter t b) = 3*t*latticeDist a b := by
  change max (((3*(t : ℤ))*b.1-(3*(t : ℤ))*a.1).natAbs)
      (((3*(t : ℤ))*b.2-(3*(t : ℤ))*a.2).natAbs) =
    3*t*max (b.1-a.1).natAbs (b.2-a.2).natAbs
  rw [← mul_sub, ← mul_sub]
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  rw [max_mul_mul_left]
  rfl

theorem gridCenter_injective {t : ℕ} (ht : 0 < t) : Injective (gridCenter t) := by
  intro a b h
  by_contra hn
  have hp := mul_pos (by omega : 0 < 3*t) (latticeDist_pos_of_ne hn)
  have he := latticeDist_gridCenter t a b
  rw [h,latticeDist_self] at he
  omega

theorem gridBox_disjoint {t : ℕ} (ht : 0 < t) {a b : Site} (h : a ≠ b) :
    Disjoint (boxAround (gridCenter t a) t) (boxAround (gridCenter t b) t) := by
  apply boxAround_disjoint_of_radius_lt
  rw [latticeDist_gridCenter]
  have h₁ := Nat.mul_le_mul_left (3*t) (latticeDist_pos_of_ne h)
  exact (by omega : 2*t < 3*t).trans_le (by simpa using h₁)

/-- The literal integer-coordinate form of the annulus R/8 ≤ |x| ≤ 7R/8. -/
def GridEligible (R t : ℕ) (a : Site) : Prop :=
  ∀ x ∈ boxAround (gridCenter t a) t, R ≤ 8*siteRadius x ∧ 8*siteRadius x ≤ 7*R

abbrev GridBox (R t : ℕ) := {a : Site // GridEligible R t a}

theorem gridBox_contains_center (t : ℕ) (a : Site) :
    gridCenter t a ∈ boxAround (gridCenter t a) t := by
  change latticeDist _ _ ≤ t
  rw [latticeDist_self]
  exact Nat.zero_le _

theorem GridBox.finite (R t : ℕ) (ht : 0 < t) : Finite (GridBox R t) := by
  let _ : Finite (boxAround 0 R) := (finite_boxAround 0 R).to_subtype
  let f (b : GridBox R t) : boxAround 0 R := ⟨gridCenter t b.val,by
    obtain ⟨_,h⟩ := b.property _ (gridBox_contains_center t b.val)
    change siteRadius (gridCenter t b.val-0) ≤ R
    rw [sub_zero]
    omega⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (gridCenter_injective ht (congrArg Subtype.val h)))

instance {R t : ℕ} [Fact (0 < t)] : Finite (GridBox R t) := GridBox.finite R t Fact.out

instance {R t : ℕ} [Fact (0 < t)] : Fintype (GridBox R t) := Fintype.ofFinite _

abbrev GridMode (R t : ℕ) := (a : GridBox R t) → Option (AnnularCandidate (gridCenter t a.val) t)

def gridModeOf (R t : ℕ) (ω : Config) : GridMode R t :=
  fun a => AnnularCandidate.select (gridCenter t a.val) t ω

variable {R t : ℕ} [Fact (0 < t)]

abbrev GridPicked (m : GridMode R t) := {a : GridBox R t // (m a).isSome}

def gridSize (m : GridMode R t) := Fintype.card (GridPicked m)

def gridPicked (m : GridMode R t) (i : Fin (gridSize m)) : GridPicked m :=
  (Fintype.equivFin (GridPicked m)).symm i

def gridPickedBox (m : GridMode R t) (i : Fin (gridSize m)) : GridBox R t :=
  (gridPicked m i).val

theorem gridPickedBox_injective (m : GridMode R t) : Injective (gridPickedBox m) :=
  Subtype.val_injective.comp (Fintype.equivFin (GridPicked m)).symm.injective

def gridPickedCandidate (m : GridMode R t) (i : Fin (gridSize m)) :
    AnnularCandidate (gridCenter t (gridPickedBox m i).val) t :=
  (m (gridPickedBox m i)).get (gridPicked m i).property

def gridContourGeometry (hR : 0 < R) (m : GridMode R t) : ReservoirGeometry (Fin (gridSize m)) :=
  contourReservoirGeometry
    (fun i => (gridPickedCandidate m i).val)
    (fun i => gridCenter t (gridPickedBox m i).val)
    (fun i => boxAround (gridCenter t (gridPickedBox m i).val) t)
    (fun _ _ hij => gridBox_disjoint Fact.out
      (fun he => hij (gridPickedBox_injective m (Subtype.ext he))))
    (fun i => (gridPickedCandidate m i).inside_subset_box)
    (fun i => (gridPickedCandidate m i).boundary_subset_box)
    (fun i h => by
      have hh := ((gridPickedBox m i).property 0 h).1
      rw [siteRadius_zero] at hh
      omega)

theorem gridContourGeometry_visible_layers (hR : 0 < R) (m : GridMode R t)
    {x : Site} (hx : siteRadius x = R ∨ siteRadius x = 2*R) :
    x ∈ (gridContourGeometry hR m).exterior := by
  intro i hi
  have hs := (gridPickedCandidate m i).inside_subset_box hi
  have hh := ((gridPickedBox m i).property x hs).2
  omega

theorem gridContourGeometry_finite (hR : 0 < R) (m : GridMode R t) (i : Fin (gridSize m)) :
    ((gridContourGeometry hR m).interior i).Finite :=
  (gridPickedCandidate m i).finite_inside

theorem gridContourGeometry_opened (hR : 0 < R) (ω : Config) :
    (gridContourGeometry hR (gridModeOf R t ω)).BoundariesOpen ω := by
  intro i
  exact (AnnularCandidate.select_some_spec
    (Option.some_get (gridPicked (gridModeOf R t ω) i).property).symm).1

theorem grid_exposed_subset_visibleBox (hR : 0 < R) (m : GridMode R t) (b : GridBox R t) :
    AnnularCandidate.exposed (gridCenter t b.val) t (m b) ⊆
      (gridContourGeometry hR m).visibleBox (2*R) := by
  intro x hx
  have hxbox : x ∈ boxAround (gridCenter t b.val) t := by
    cases he : m b with
    | none => simpa [AnnularCandidate.exposed,he] using hx
    | some a =>
      have h' : x ∈ boxAround (gridCenter t b.val) t \ a.inside := by
        simpa [AnnularCandidate.exposed,he] using hx
      exact h'.1
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases h : b = gridPickedBox m j
    · subst b
      let C := gridPickedCandidate m j
      have hh : m (gridPickedBox m j) = some C := (Option.some_get (gridPicked m j).property).symm
      have hx' : x ∈ boxAround (gridCenter t (gridPickedBox m j).val) t \ C.inside := by
        simpa [AnnularCandidate.exposed,hh] using hx
      exact hx'.2 hj
    · have hJ := (gridPickedCandidate m j).inside_subset_box hj
      exact Set.disjoint_left.mp (gridBox_disjoint Fact.out (fun he => h (Subtype.ext he))) hxbox hJ
  · have hh := (b.property x hxbox).2
    change siteRadius x ≤ 2*R
    omega

/-- The actual deterministic grid exploration feeds the Bernoulli
record partition once planar exterior-envelope enlargement is proved.
No mass decomposition, shell measurability or independence hypothesis
is supplied here. -/
def gridExploration (hR : 0 < R)
    (henv : ∀ b : GridBox R t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t) :
    ReservoirExploration R (GridMode R t) where
  size := gridSize
  layout := gridContourGeometry hR
  select := gridModeOf R t
  stable := by
    intro ω ω' h
    funext b
    exact AnnularCandidate.select_stable_of_exteriorEnvelope (henv b)
      (fun _ hx => h (grid_exposed_subset_visibleBox hR (gridModeOf R t ω) b hx))
  opened := gridContourGeometry_opened hR
  finite_interior := gridContourGeometry_finite hR
  visible_layers := fun m _ hx => gridContourGeometry_visible_layers hR m hx

#print axioms gridBox_disjoint
#print axioms gridExploration

end KiwiLean.R404.Triangular

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# R193: the crosspolytope lower example

Only the lower example from the statement of R193 is formalized here.
No upper slicing bound for a general convex body is asserted.
-/

namespace KiwiLean.R193

open Set Module

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev IntPoint (n : ℕ) := Fin n → ℤ

def realGrid {n : ℕ} (z : IntPoint n) : Point n := fun i => (z i : ℝ)
def axis {n : ℕ} (i : Fin n) : Point n := Pi.single i 1
def intAxis {n : ℕ} (i : Fin n) : IntPoint n := Pi.single i 1
def mass {n : ℕ} (x : Point n) : ℝ := ∑ i, |x i|
def crosspolytope (n : ℕ) : Set (Point n) := {x | mass x ≤ 1}
def signedVertices (n : ℕ) : Set (Point n) :=
  Set.range (axis (n := n)) ∪ Set.range (fun i : Fin n => -axis i)

variable {n : ℕ}

@[simp] theorem realGrid_zero : realGrid (0 : IntPoint n) = 0 := by
  ext i
  simp [realGrid]

@[simp] theorem realGrid_neg (z : IntPoint n) : realGrid (-z) = -realGrid z := by
  ext i
  simp [realGrid]

@[simp] theorem realGrid_intAxis (i : Fin n) : realGrid (intAxis i) = axis i := by
  funext j
  by_cases same : j = i
  · subst j
    simp [realGrid, intAxis, axis]
  · simp [realGrid, intAxis, axis, Pi.single_eq_of_ne same]

@[simp] theorem mass_zero : mass (0 : Point n) = 0 := by simp [mass]
@[simp] theorem mass_neg (x : Point n) : mass (-x) = mass x := by simp [mass]
@[simp] theorem mass_axis (i : Fin n) : mass (axis i) = 1 := by
  classical
  simp [mass, axis, Pi.single_apply, apply_ite, Finset.sum_ite_eq']

theorem zero_mem_crosspolytope : (0 : Point n) ∈ crosspolytope n := by simp [crosspolytope]
theorem axis_mem_crosspolytope (i : Fin n) : axis i ∈ crosspolytope n := by simp [crosspolytope]
theorem neg_mem_crosspolytope_iff {x : Point n} :
    -x ∈ crosspolytope n ↔ x ∈ crosspolytope n := by simp [crosspolytope]

theorem convex_crosspolytope : Convex ℝ (crosspolytope n) := by
  intro x hx y hy a b ha hb total
  change mass x ≤ 1 at hx
  change mass y ≤ 1 at hy
  change mass (a • x + b • y) ≤ 1
  calc
    _ ≤ ∑ i, (a * |x i| + b * |y i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg ha, abs_of_nonneg hb] using (abs_add_le (a * x i) (b * y i))
    _ = a * mass x + b * mass y := by
      simp only [mass, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by simpa using total

theorem signedVertices_subset_crosspolytope : signedVertices n ⊆ crosspolytope n := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact axis_mem_crosspolytope i
  · exact neg_mem_crosspolytope_iff.mpr (axis_mem_crosspolytope i)

private theorem zero_mem_signedHull (positiveDim : 0 < n) :
    (0 : Point n) ∈ convexHull ℝ (signedVertices n) := by
  let i : Fin n := ⟨0, positiveDim⟩
  have pos : axis i ∈ convexHull ℝ (signedVertices n) :=
    subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
  have neg : -axis i ∈ convexHull ℝ (signedVertices n) :=
    subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)
  have mid : (1 / 2 : ℝ) • axis i + (1 / 2 : ℝ) • (-axis i) ∈ convexHull ℝ (signedVertices n) :=
    (convex_convexHull ℝ (signedVertices n)) pos neg (by norm_num) (by norm_num) (by norm_num)
  simpa only [smul_neg, add_neg_cancel] using mid

/-- The ℓ1 unit ball is exactly the convex hull of the signed coordinate axes. -/
theorem crosspolytope_eq_signedHull (positiveDim : 0 < n) :
    crosspolytope n = convexHull ℝ (signedVertices n) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min signedVertices_subset_crosspolytope convex_crosspolytope)
  intro x hx
  let w : Option (Fin n) → ℝ := fun o => o.elim (1 - mass x) (fun i => |x i|)
  let v : Option (Fin n) → Point n := fun o =>
    o.elim 0 (fun i => if 0 ≤ x i then axis i else -axis i)
  have wNonnegative (o : Option (Fin n)) : 0 ≤ w o := by
    cases o with
    | none => exact sub_nonneg.mpr hx
    | some i => exact abs_nonneg (x i)
  have total : (∑ o, w o) = 1 := by
    rw [Fintype.sum_option]
    change (1 - mass x) + (∑ i, |x i|) = 1
    unfold mass
    ring
  have vertexMem (o : Option (Fin n)) : v o ∈ convexHull ℝ (signedVertices n) := by
    cases o with
    | none => exact zero_mem_signedHull positiveDim
    | some i =>
      change (if 0 ≤ x i then axis i else -axis i) ∈ convexHull ℝ (signedVertices n)
      split
      · exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
      · exact subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)
  have combo := (convex_convexHull ℝ (signedVertices n)).sum_mem
    (fun o _ => wNonnegative o) total (fun o _ => vertexMem o)
  have comboEq : (∑ o, w o • v o) = x := by
    rw [Fintype.sum_option]
    simp only [w, v, Option.elim_none, Option.elim_some, smul_zero, zero_add]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · by_cases nonnegative : 0 ≤ x j
      · simp [nonnegative, axis, abs_of_nonneg nonnegative]
      · simp [nonnegative, axis, abs_of_neg (lt_of_not_ge nonnegative)]
    · intro i _ different
      by_cases nonnegative : 0 ≤ x i
      · simp [nonnegative, axis, Pi.single_eq_of_ne different.symm]
      · simp [nonnegative, axis, Pi.single_eq_of_ne different.symm]
    · simp
  rwa [comboEq] at combo

theorem axis_injective : Function.Injective (axis (n := n)) := by
  intro i j same
  by_contra different
  have atI := congrFun same i
  simp [axis, Pi.single_eq_of_ne different] at atI

theorem intAxis_injective : Function.Injective (intAxis (n := n)) := by
  intro i j same
  apply axis_injective
  simpa only [realGrid_intAxis] using congrArg realGrid same

theorem axis_linearIndependent : LinearIndependent ℝ (axis (n := n)) := by
  have axesAreBasis : axis (n := n) = (Pi.basisFun ℝ (Fin n) : Fin n → Point n) := by
    funext i
    simp only [axis, Pi.basisFun_apply]
  rw [axesAreBasis]
  exact (Pi.basisFun ℝ (Fin n)).linearIndependent

theorem signedVertices_spans : Submodule.span ℝ (signedVertices n) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin n)).span_eq]
  exact Submodule.span_mono fun x ⟨i, hi⟩ => Or.inl ⟨i, by simpa only [axis, Pi.basisFun_apply] using hi⟩

private theorem gridMass (z : IntPoint n) : mass (realGrid z) = ((∑ i, (z i).natAbs : ℕ) : ℝ) := by
  simp only [mass, realGrid, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

/-- Every lattice point of the crosspolytope is zero or one signed coordinate vector. -/
theorem intPoint_mem_crosspolytope_iff (z : IntPoint n) :
    realGrid z ∈ crosspolytope n ↔ z = 0 ∨ ∃ i : Fin n, z = intAxis i ∨ z = -intAxis i := by
  constructor
  · intro inside
    have massLe : (∑ i, (z i).natAbs) ≤ 1 := by
      have h : mass (realGrid z) ≤ 1 := inside
      rw [gridMass] at h
      exact_mod_cast h
    by_cases zero : z = 0
    · exact Or.inl zero
    · have pick : ∃ i : Fin n, z i ≠ 0 := by
        by_contra! allZero
        exact zero (funext allZero)
      obtain ⟨i, nonzero⟩ := pick
      have pos : 1 ≤ (z i).natAbs := Nat.one_le_iff_ne_zero.mpr
        (fun h => nonzero (Int.natAbs_eq_zero.mp h))
      have leTotal : (z i).natAbs ≤ ∑ j : Fin n, (z j).natAbs :=
        Finset.single_le_sum (f := fun j => (z j).natAbs) (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (z j).natAbs) (Finset.mem_univ i)
      have absOne : (z i).natAbs = 1 := by omega
      have elsewhere (j : Fin n) (different : j ≠ i) : z j = 0 := by
        by_contra jNz
        have jPos : 1 ≤ (z j).natAbs := Nat.one_le_iff_ne_zero.mpr
          (fun h => jNz (Int.natAbs_eq_zero.mp h))
        have pairLe : (z i).natAbs + (z j).natAbs ≤ ∑ k : Fin n, (z k).natAbs := by
          calc
            _ = ∑ k ∈ ({i, j} : Finset (Fin n)), (z k).natAbs := by
              simp [Finset.sum_insert, different.symm]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        omega
      right
      refine ⟨i, ?_⟩
      rcases Int.natAbs_eq_iff.mp absOne with value | value
      · left
        funext j
        by_cases same : j = i
        · subst j
          simpa [intAxis] using value
        · simp [intAxis, Pi.single_eq_of_ne same, elsewhere j same]
      · right
        funext j
        by_cases same : j = i
        · subst j
          simpa [intAxis] using value
        · simp [intAxis, Pi.single_eq_of_ne same, elsewhere j same]
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    · simpa only [realGrid_zero] using zero_mem_crosspolytope
    · simpa only [realGrid_intAxis] using axis_mem_crosspolytope i
    · simpa only [realGrid_neg, realGrid_intAxis] using
        (neg_mem_crosspolytope_iff.mpr (axis_mem_crosspolytope i))


section Counting

noncomputable def pointsOnAxes (s : Finset (Fin n)) : Finset (IntPoint n) := by
  classical
  exact insert 0 ((s.image intAxis) ∪ (s.image fun i => -intAxis i))

theorem mem_pointsOnAxes_iff (s : Finset (Fin n)) (z : IntPoint n) :
    z ∈ pointsOnAxes s ↔ z = 0 ∨ ∃ i ∈ s, z = intAxis i ∨ z = -intAxis i := by
  classical
  unfold pointsOnAxes
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (zero | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl zero
    · exact Or.inr ⟨i, hi, Or.inl rfl⟩
    · exact Or.inr ⟨i, hi, Or.inr rfl⟩
  · rintro (zero | ⟨i, hi, rfl | rfl⟩)
    · exact Or.inl zero
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

private theorem intAxis_ne_zero (i : Fin n) : intAxis i ≠ 0 := by
  intro impossible
  have entry := congrFun impossible i
  simp [intAxis] at entry

private theorem intAxis_ne_negIntAxis (i j : Fin n) : intAxis i ≠ -intAxis j := by
  intro impossible
  have entry := congrFun impossible i
  by_cases same : i = j
  · subst j
    norm_num [intAxis] at entry
  · simp [intAxis, Pi.single_eq_of_ne same] at entry

/-- Count zero and two signed lattice points for each included axis. -/
theorem card_pointsOnAxes (s : Finset (Fin n)) : (pointsOnAxes s).card = 1 + 2 * s.card := by
  classical
  have negInjective : Function.Injective (fun i : Fin n => -intAxis i) := by
    intro i j equality
    exact intAxis_injective (neg_injective equality)
  have noOverlap : Disjoint (s.image intAxis) (s.image fun i => -intAxis i) := by
    refine Finset.disjoint_left.mpr fun z hp hn => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hn
    exact intAxis_ne_negIntAxis i j eq.symm
  have zeroNotThere : (0 : IntPoint n) ∉ (s.image intAxis) ∪ (s.image fun i => -intAxis i) := by
    intro inUnion
    rcases Finset.mem_union.mp inUnion with positive | negative
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp positive
      exact intAxis_ne_zero i eq
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp negative
      exact intAxis_ne_zero i (neg_eq_zero.mp eq)
  unfold pointsOnAxes
  rw [Finset.card_insert_of_notMem zeroNotThere, Finset.card_union_of_disjoint noOverlap,
    Finset.card_image_of_injective _ intAxis_injective, Finset.card_image_of_injective _ negInjective]
  omega

noncomputable def axesIn (H : Submodule ℝ (Point n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => axis i ∈ H

@[simp] theorem mem_axesIn (H : Submodule ℝ (Point n)) (i : Fin n) :
    i ∈ axesIn H ↔ axis i ∈ H := by
  classical
  simp [axesIn]

noncomputable def slicePoints (H : Submodule ℝ (Point n)) : Finset (IntPoint n) :=
  pointsOnAxes (axesIn H)

/-- The finite set genuinely enumerates every lattice point in the geometric section. -/
theorem mem_slicePoints_iff (H : Submodule ℝ (Point n)) (z : IntPoint n) :
    z ∈ slicePoints H ↔ realGrid z ∈ crosspolytope n ∧ realGrid z ∈ H := by
  rw [slicePoints, mem_pointsOnAxes_iff]
  constructor
  · rintro (rfl | ⟨i, hI, rfl | rfl⟩)
    · simpa only [realGrid_zero] using And.intro zero_mem_crosspolytope H.zero_mem
    · simpa only [realGrid_intAxis] using And.intro (axis_mem_crosspolytope i) ((mem_axesIn H i).mp hI)
    · simpa only [realGrid_neg, realGrid_intAxis] using And.intro
        (neg_mem_crosspolytope_iff.mpr (axis_mem_crosspolytope i)) (H.neg_mem ((mem_axesIn H i).mp hI))
  · rintro ⟨body, inSection⟩
    rcases (intPoint_mem_crosspolytope_iff z).mp body with rfl | ⟨i, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, (mem_axesIn H i).mpr (by simpa only [realGrid_intAxis] using inSection), Or.inl rfl⟩
    · have hNeg : -axis i ∈ H := by simpa only [realGrid_neg, realGrid_intAxis] using inSection
      have hPos : axis i ∈ H := by simpa only [neg_neg] using H.neg_mem hNeg
      exact Or.inr ⟨i, (mem_axesIn H i).mpr hPos, Or.inr rfl⟩

theorem card_slicePoints (H : Submodule ℝ (Point n)) :
    (slicePoints H).card = 1 + 2 * (axesIn H).card := card_pointsOnAxes _

/-- Independent coordinate vectors included in a section cannot outnumber its dimension. -/
theorem card_axesIn_le_finrank (H : Submodule ℝ (Point n)) :
    (axesIn H).card ≤ finrank ℝ H := by
  let v : ↥(axesIn H) → H := fun i =>
    ⟨axis i.val, (mem_axesIn H i.val).mp i.property⟩
  have inAmbient : LinearIndependent ℝ (H.subtype ∘ v) :=
    axis_linearIndependent.comp _ Subtype.val_injective
  have inSection := LinearIndependent.of_comp H.subtype inAmbient
  simpa only [Fintype.card_coe] using inSection.fintype_card_le_finrank

theorem card_slicePoints_le_finrank (H : Submodule ℝ (Point n)) :
    (slicePoints H).card ≤ 2 * finrank ℝ H + 1 := by
  rw [card_slicePoints]
  have bound := card_axesIn_le_finrank H
  omega

/-- All lattice points of the body before taking a section. -/
noncomputable def fullPoints (n : ℕ) : Finset (IntPoint n) :=
  pointsOnAxes Finset.univ

theorem mem_fullPoints_iff (z : IntPoint n) :
    z ∈ fullPoints n ↔ realGrid z ∈ crosspolytope n := by
  rw [fullPoints, mem_pointsOnAxes_iff, intPoint_mem_crosspolytope_iff]
  simp

theorem card_fullPoints (n : ℕ) : (fullPoints n).card = 2 * n + 1 := by
  simp [fullPoints, card_pointsOnAxes, add_comm]

theorem fullPoints_spans (n : ℕ) :
    Submodule.span ℝ (realGrid '' (fullPoints n : Set (IntPoint n))) = ⊤ := by
  apply top_unique
  rw [← signedVertices_spans]
  apply Submodule.span_mono
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · refine ⟨intAxis i, (mem_fullPoints_iff _).mpr ?_, realGrid_intAxis i⟩
    simpa only [realGrid_intAxis] using axis_mem_crosspolytope i
  · refine ⟨-intAxis i, (mem_fullPoints_iff _).mpr ?_, ?_⟩
    · simpa only [realGrid_neg, realGrid_intAxis] using
        (neg_mem_crosspolytope_iff.mpr (axis_mem_crosspolytope i))
    · simp only [realGrid_neg, realGrid_intAxis]

/-- A coordinate section, allowing precisely the coordinates in s. -/
def coordinateSection (s : Finset (Fin n)) : Submodule ℝ (Point n) where
  carrier := {x | ∀ i, i ∉ s → x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y hx hy i outside
    simp only [Pi.add_apply, hx i outside, hy i outside, add_zero]
  smul_mem' := by
    intro a x hx i outside
    simp only [Pi.smul_apply, hx i outside, smul_zero]

theorem axis_mem_coordinateSection_iff (s : Finset (Fin n)) (i : Fin n) :
    axis i ∈ coordinateSection s ↔ i ∈ s := by
  change (∀ j, j ∉ s → axis i j = 0) ↔ i ∈ s
  constructor
  · intro h
    by_contra outside
    have impossible := h i outside
    simp [axis] at impossible
  · intro inside j outside
    have different : j ≠ i := fun same => outside (same.symm ▸ inside)
    simp [axis, Pi.single_eq_of_ne different]

theorem axesIn_coordinateSection (s : Finset (Fin n)) : axesIn (coordinateSection s) = s := by
  ext i
  rw [mem_axesIn, axis_mem_coordinateSection_iff]

/-- A coordinate section is a lattice subspace, spanned by the included integer axes. -/
theorem span_coordinateAxes (s : Finset (Fin n)) :
    Submodule.span ℝ (axis '' (s : Set (Fin n))) = coordinateSection s := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (axis_mem_coordinateSection_iff s i).mpr hi
  · intro x hx
    have repr : (∑ i ∈ s, x i • axis i) = x := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases inside : j ∈ s
      · rw [Finset.sum_eq_single j]
        · simp [axis]
        · intro i _ different
          simp [axis, Pi.single_eq_of_ne different.symm]
        · exact fun notInside => (notInside inside).elim
      · calc
          _ = 0 := Finset.sum_eq_zero fun i inS => by
            have different : j ≠ i := fun same => inside (same.symm ▸ inS)
            simp [axis, Pi.single_eq_of_ne different]
          _ = x j := (show ∀ i, i ∉ s → x i = 0 from hx) j inside |>.symm
    rw [← repr]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private noncomputable def coordinateSectionEquiv (s : Finset (Fin n)) :
    (↥s → ℝ) ≃ₗ[ℝ] coordinateSection s := by
  classical
  exact {
    toFun := fun f => ⟨fun i => if hi : i ∈ s then f ⟨i, hi⟩ else 0, by
      intro i outside
      simp [outside]⟩
    invFun := fun x i => x.val i.val
    left_inv := by
      intro f
      funext i
      simp [i.property]
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      by_cases inside : i ∈ s
      · simp [inside]
      · have hx : ∀ j, j ∉ s → x.val j = 0 := x.property
        simp [inside, hx i inside]
    map_add' := by
      intro x y
      apply Subtype.ext
      funext i
      by_cases inside : i ∈ s <;> simp [inside]
    map_smul' := by
      intro a x
      apply Subtype.ext
      funext i
      by_cases inside : i ∈ s <;> simp [inside] }

theorem finrank_coordinateSection (s : Finset (Fin n)) :
    finrank ℝ (coordinateSection s) = s.card := by
  rw [← (coordinateSectionEquiv s).finrank_eq, Module.finrank_pi, Fintype.card_coe]

theorem card_slicePoints_coordinateSection (s : Finset (Fin n)) :
    (slicePoints (coordinateSection s)).card = 2 * s.card + 1 := by
  rw [card_slicePoints, axesIn_coordinateSection, add_comm]

/-- The dimensional count is sharp for every dimension, attained by a coordinate lattice section. -/
theorem exactDimensionalSliceCount (d : ℕ) (fits : d ≤ n) :
    ∃ s : Finset (Fin n), s.card = d ∧ finrank ℝ (coordinateSection s) = d ∧
      (slicePoints (coordinateSection s)).card = 2 * d + 1 ∧
      ∀ H : Submodule ℝ (Point n), finrank ℝ H = d → (slicePoints H).card ≤ 2 * d + 1 := by
  let s := (Finset.univ : Finset (Fin d)).map (Fin.castLEEmb fits)
  have count : s.card = d := by simp [s]
  refine ⟨s, count, (finrank_coordinateSection s).trans count,
    ?_, fun H dimH => ?_⟩
  · rw [card_slicePoints_coordinateSection, count]
  · simpa only [dimH] using card_slicePoints_le_finrank H

end Counting


section Volume

open MeasureTheory
open scoped ENNReal

theorem continuous_mass (n : ℕ) : Continuous (mass (n := n)) := by
  unfold mass
  fun_prop

theorem isCompact_crosspolytope (n : ℕ) : IsCompact (crosspolytope n) := by
  have closed : IsClosed (crosspolytope n) := isClosed_le (continuous_mass n) continuous_const
  refine (isCompact_Icc (a := fun _ : Fin n => (-1 : ℝ)) (b := fun _ => (1 : ℝ))).of_isClosed_subset closed ?_
  intro x hx
  have each (i : Fin n) : |x i| ≤ 1 := by
    have single : |x i| ≤ mass x :=
      Finset.single_le_sum (f := fun j => |x j|) (fun j (_ : j ∈ Finset.univ) => abs_nonneg (x j))
        (Finset.mem_univ i)
    exact single.trans hx
  exact ⟨fun i => (abs_le.mp (each i)).1, fun i => (abs_le.mp (each i)).2⟩

theorem crosspolytope_interior_nonempty (n : ℕ) : (interior (crosspolytope n)).Nonempty := by
  let openBody : Set (Point n) := {x | mass x < 1}
  have openInside : IsOpen openBody := isOpen_lt (continuous_mass n) continuous_const
  have contained : openBody ⊆ crosspolytope n := fun _ x => (show mass _ < 1 from x).le
  exact ⟨0, interior_maximal contained openInside (by simp [openBody])⟩

/-- The standard integral lattice, as an actual ℤ-submodule of the real coordinate space. -/
noncomputable def standardLattice (n : ℕ) : Submodule ℤ (Point n) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

theorem mem_standardLattice_iff (x : Point n) : x ∈ standardLattice n ↔ ∃ z, realGrid z = x := by
  unfold standardLattice
  rw [(Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ]
  constructor
  · intro hx
    choose z hz using hx
    refine ⟨z, ?_⟩
    funext i
    simpa [realGrid] using hz i
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, by simp [realGrid]⟩

theorem covolume_standardLattice (n : ℕ) : ZLattice.covolume (standardLattice n) = 1 := by
  have basisMatrix : Matrix.of (Pi.basisFun ℝ (Fin n) : Fin n → Point n) = 1 := by
    ext i j
    by_cases same : i = j
    · subst j
      simp only [Matrix.of_apply, Pi.basisFun_apply, Pi.single_eq_same, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne same]
      simp only [Matrix.of_apply, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm same)]
  unfold standardLattice
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin n)) volume),
    ZSpan.volume_real_fundamentalDomain, basisMatrix, Matrix.det_one, abs_one]

/-- Product Lebesgue volume of the actual closed ℓ1 ball, not an input value. -/
theorem volume_crosspolytope (n : ℕ) (positiveDim : 0 < n) :
    volume (crosspolytope n) = ENNReal.ofReal ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
  let nonempty : Nonempty (Fin n) := ⟨⟨0, positiveDim⟩⟩
  have ballVolume := @MeasureTheory.volume_sum_rpow_le (Fin n) _ nonempty 1 le_rfl 1
  have gammaTwo : Real.Gamma ((1 : ℝ) + 1) = 1 := by norm_num
  simpa only [crosspolytope, mass, div_one, Real.rpow_one, gammaTwo, Fintype.card_fin,
    Real.Gamma_nat_eq_factorial, ENNReal.ofReal_one, one_pow, one_mul, mul_one] using ballVolume

theorem volumeReal_crosspolytope (n : ℕ) (positiveDim : 0 < n) :
    (volume (crosspolytope n)).toReal = (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  rw [volume_crosspolytope n positiveDim, ENNReal.toReal_ofReal (by positivity)]

/-- The normalization in R193, with the actual lattice covolume. -/
noncomputable def volumeRadius (n : ℕ) : ℝ :=
  ((volume (crosspolytope n)).toReal / ZLattice.covolume (standardLattice n)) ^ (1 / (n : ℝ))

theorem volumeRadius_pos (n : ℕ) (positiveDim : 0 < n) : 0 < volumeRadius n := by
  rw [volumeRadius, volumeReal_crosspolytope n positiveDim, covolume_standardLattice, div_one]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem volumeRadius_pow (n : ℕ) (positiveDim : 0 < n) :
    volumeRadius n ^ n = (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  have nNonzero : (n : ℝ) ≠ 0 := by exact_mod_cast positiveDim.ne'
  rw [volumeRadius, volumeReal_crosspolytope n positiveDim, covolume_standardLattice, div_one]
  rw [← Real.rpow_natCast (((2 : ℝ) ^ n / (n.factorial : ℝ)) ^ (1 / (n : ℝ))) n]
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ nNonzero, Real.rpow_one]

private theorem factorial_ge_dim_div_e_pow (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have posFact : 0 < (n.factorial : ℝ) := by positivity
  have powerExp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos (Real.exp_pos 1) _)).mpr
  simpa only [powerExp, mul_comm] using (div_le_iff₀ posFact).mp h

theorem volumeRadius_le (n : ℕ) (positiveDim : 0 < n) :
    volumeRadius n ≤ 2 * Real.exp 1 / (n : ℝ) := by
  have ratioPositive : 0 < 2 * Real.exp 1 / (n : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ (volumeRadius_pos n positiveDim).le ratioPositive.le positiveDim.ne').mp
  calc
    volumeRadius n ^ n = (2 : ℝ) ^ n / (n.factorial : ℝ) := volumeRadius_pow n positiveDim
    _ ≤ (2 : ℝ) ^ n / (((n : ℝ) / Real.exp 1) ^ n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_ge_dim_div_e_pow n)
    _ = (2 * Real.exp 1 / (n : ℝ)) ^ n := by rw [← div_pow, div_div_eq_mul_div]

/-- Any proposed slicing factor that works on this actual body is at least
(n/(2e))^j. The proof uses the computed Lebesgue volume and covolume. -/
theorem lowerFactor_from_crosspolytope {n j : ℕ} (positiveDim : 0 < n)
    (H : Submodule ℝ (Point n)) {D : ℝ}
    (proposed : ((fullPoints n).card : ℝ) ≤
      D * volumeRadius n ^ j * ((slicePoints H).card : ℝ)) :
    ((n : ℝ) / (2 * Real.exp 1)) ^ j ≤ D := by
  have slicePos : 0 < ((slicePoints H).card : ℝ) := by
    exact_mod_cast (show 0 < (slicePoints H).card by rw [card_slicePoints]; omega)
  have sliceLeFull : ((slicePoints H).card : ℝ) ≤ (fullPoints n).card := by
    exact_mod_cast (Finset.card_le_card fun z hz =>
      (mem_fullPoints_iff z).mpr ((mem_slicePoints_iff H z).mp hz).1)
  have unitLe : 1 ≤ D * volumeRadius n ^ j := by
    by_contra! less
    have strictlyLess := mul_lt_mul_of_pos_right less slicePos
    rw [one_mul] at strictlyLess
    exact (lt_irrefl _ (proposed.trans_lt (strictlyLess.trans_le sliceLeFull)))
  calc
    _ = 1 / ((2 * Real.exp 1 / (n : ℝ)) ^ j) := by rw [← inv_eq_one_div, ← inv_pow, inv_div]
    _ ≤ 1 / (volumeRadius n ^ j) :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos (volumeRadius_pos n positiveDim) j)
        (pow_le_pow_left₀ (volumeRadius_pos n positiveDim).le (volumeRadius_le n positiveDim) j)
    _ ≤ D := (div_le_iff₀ (pow_pos (volumeRadius_pos n positiveDim) j)).mpr unitLe

/-- The lower-bound obstruction in exactly the codimension range of R193. -/
theorem discreteSlicingLowerBound {n j : ℕ} (dimAtLeastTwo : 2 ≤ n) (_positiveCodim : 1 ≤ j)
    (_properCodim : j < n) {D : ℝ}
    (candidateOnThisBody : ∃ H : Submodule ℝ (Point n), finrank ℝ H = n - j ∧
      ((fullPoints n).card : ℝ) ≤ D * volumeRadius n ^ j * ((slicePoints H).card : ℝ)) :
    ((n : ℝ) / (2 * Real.exp 1)) ^ j ≤ D := by
  obtain ⟨H, _, bound⟩ := candidateOnThisBody
  exact lowerFactor_from_crosspolytope (by omega) H bound

end Volume


section RealSections

/-- Distinct integer coordinate tuples give distinct points of the real lattice. -/
theorem realGrid_injective : Function.Injective (realGrid (n := n)) := by
  intro u v same
  funext i
  have castSame : (u i : ℝ) = (v i : ℝ) := congrFun same i
  exact_mod_cast castSame

noncomputable def realSlicePoints (H : Submodule ℝ (Point n)) : Finset (Point n) := by
  classical
  exact (slicePoints H).image realGrid

/-- In real coordinates this finite set is exactly K∩H∩Λ. -/
theorem mem_realSlicePoints_iff (H : Submodule ℝ (Point n)) (x : Point n) :
    x ∈ realSlicePoints H ↔ x ∈ crosspolytope n ∧ x ∈ H ∧ x ∈ standardLattice n := by
  classical
  rw [realSlicePoints, Finset.mem_image]
  constructor
  · rintro ⟨z, inside, rfl⟩
    obtain ⟨body, sectionMem⟩ := (mem_slicePoints_iff H z).mp inside
    exact ⟨body, sectionMem, (mem_standardLattice_iff _).mpr ⟨z, rfl⟩⟩
  · rintro ⟨body, sectionMem, grid⟩
    obtain ⟨z, rfl⟩ := (mem_standardLattice_iff x).mp grid
    exact ⟨z, (mem_slicePoints_iff H z).mpr ⟨body, sectionMem⟩, rfl⟩

theorem card_realSlicePoints (H : Submodule ℝ (Point n)) :
    (realSlicePoints H).card = (slicePoints H).card := by
  classical
  exact Finset.card_image_of_injective _ realGrid_injective

theorem card_realSlicePoints_top (n : ℕ) :
    (realSlicePoints (⊤ : Submodule ℝ (Point n))).card = 2 * n + 1 := by
  rw [card_realSlicePoints, card_slicePoints]
  have axesAll : axesIn (⊤ : Submodule ℝ (Point n)) = Finset.univ := by
    ext i
    simp
  simp [axesAll, add_comm]

/-- The factor required by a single section of the crosspolytope. -/
noncomputable def normalizedSectionFactor (j : ℕ) (H : Submodule ℝ (Point n)) : ℝ :=
  ((realSlicePoints (⊤ : Submodule ℝ (Point n))).card : ℝ) /
    (volumeRadius n ^ j * ((realSlicePoints H).card : ℝ))

/-- The exact best normalized factor for the crosspolytope itself, at a fixed
section dimension and with the supplied codimension exponent. -/
theorem exactCrosspolytopeFactor (d j : ℕ) (positiveDim : 0 < n) (fits : d ≤ n) :
    ∃ s : Finset (Fin n), s.card = d ∧ finrank ℝ (coordinateSection s) = d ∧
      normalizedSectionFactor j (coordinateSection s) =
        (2 * (n : ℝ) + 1) / (volumeRadius n ^ j * (2 * (d : ℝ) + 1)) ∧
      ∀ H : Submodule ℝ (Point n), finrank ℝ H = d →
        (2 * (n : ℝ) + 1) / (volumeRadius n ^ j * (2 * (d : ℝ) + 1)) ≤ normalizedSectionFactor j H := by
  obtain ⟨s, size, dim, attains, bound⟩ := exactDimensionalSliceCount d fits
  have full : ((realSlicePoints (⊤ : Submodule ℝ (Point n))).card : ℝ) = 2 * (n : ℝ) + 1 := by
    exact_mod_cast card_realSlicePoints_top n
  have atS : ((realSlicePoints (coordinateSection s)).card : ℝ) = 2 * (d : ℝ) + 1 := by
    rw [card_realSlicePoints]
    exact_mod_cast attains
  refine ⟨s, size, dim, ?_, ?_⟩
  · rw [normalizedSectionFactor, full, atS]
  · intro H hd
    rw [normalizedSectionFactor, full]
    have countLe : ((realSlicePoints H).card : ℝ) ≤ 2 * (d : ℝ) + 1 := by
      rw [card_realSlicePoints]
      exact_mod_cast bound H hd
    have countPos : 0 < ((realSlicePoints H).card : ℝ) := by
      rw [card_realSlicePoints]
      exact_mod_cast (show 0 < (slicePoints H).card by rw [card_slicePoints]; omega)
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (pow_pos (volumeRadius_pos n positiveDim) j) countPos)
      (mul_le_mul_of_nonneg_left countLe (pow_nonneg (volumeRadius_pos n positiveDim).le j))

/-- R193's lower obstruction, written using finite subsets of the real lattice
and actual product Lebesgue volume. -/
theorem discreteSlicingLowerBound_real {n j : ℕ} (dimAtLeastTwo : 2 ≤ n) (positiveCodim : 1 ≤ j)
    (properCodim : j < n) {D : ℝ}
    (candidateOnThisBody : ∃ H : Submodule ℝ (Point n), finrank ℝ H = n - j ∧
      ((realSlicePoints (⊤ : Submodule ℝ (Point n))).card : ℝ) ≤
        D * volumeRadius n ^ j * ((realSlicePoints H).card : ℝ)) :
    ((n : ℝ) / (2 * Real.exp 1)) ^ j ≤ D := by
  obtain ⟨H, dim, proposed⟩ := candidateOnThisBody
  apply discreteSlicingLowerBound dimAtLeastTwo positiveCodim properCodim
  refine ⟨H, dim, ?_⟩
  rw [card_realSlicePoints_top, card_realSlicePoints] at proposed
  simpa only [card_fullPoints] using proposed

end RealSections

end KiwiLean.R193

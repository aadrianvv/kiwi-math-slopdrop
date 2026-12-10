import KiwiLean.Nill.Wave1_1IntrinsicLattice
import Mathlib.Analysis.Convex.Hull

namespace KiwiLean.Wave1_1

def faceDirection {E J : Type*} [AddCommGroup E] [Module ℝ E]
    (v : J → E) (base : J) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun j => v j - v base))

/-- Intrinsic lattice of affine face coordinates: translating by a lattice
vertex identifies the lattice on the affine hull with a full lattice in the
span of the vertex differences. -/
theorem face_lattice_basis
    {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite I] (b : Module.Basis I ℝ E) (v : J → E) (base : J)
    (hv : ∀ j, v j ∈ Submodule.span ℤ (Set.range b)) :
    ∃ B : Module.Basis (Fin (Module.finrank ℝ (faceDirection v base))) ℝ (faceDirection v base),
      (∀ x : faceDirection v base,
        x ∈ Submodule.span ℤ (Set.range B) ↔ (x : E) + v base ∈ Submodule.span ℤ (Set.range b)) := by
  let W := faceDirection v base
  let L := Submodule.span ℤ (Set.range b)
  let w (j : J) : W := ⟨v j - v base, Submodule.subset_span ⟨j,rfl⟩⟩
  have hs : Submodule.span ℝ (Set.range w) = ⊤ := by
    apply (Submodule.map_injective_of_injective W.subtype_injective)
    rw [Submodule.map_span, Submodule.map_subtype_top]
    have he : W.subtype '' Set.range w = Set.range (fun j => v j - v base) := by
      ext x
      constructor
      · rintro ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩
      · rintro ⟨j,rfl⟩; exact ⟨w j,⟨j,rfl⟩,rfl⟩
    rw [he]
    rfl
  obtain ⟨B,hB⟩ := exists_intrinsic_lattice_basis b W.subtype W.subtype_injective (Set.range w) hs
    (by rintro _ ⟨j,rfl⟩; exact L.sub_mem (hv j) (hv base))
  refine ⟨B,fun x => ?_⟩
  rw [hB]
  change (x:E) ∈ L ↔ (x:E)+v base ∈ L
  constructor
  · intro hx
    exact L.add_mem hx (hv base)
  · intro hx
    have H := L.sub_mem hx (hv base)
    simpa only [add_sub_cancel_right] using H


def faceShift {E J : Type*} [AddCommGroup E] [Module ℝ E]
    (v : J → E) (base : J) (j : J) : faceDirection v base :=
  ⟨v j - v base, Submodule.subset_span ⟨j,rfl⟩⟩

open scoped Pointwise in
/-- The intrinsic lattice chart preserves every dilation count, including
height zero. Translation scales with the dilation. -/
theorem face_lattice_counts
    {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite I] (b : Module.Basis I ℝ E) (v : J → E) (base : J)
    (hv : ∀ j, v j ∈ Submodule.span ℤ (Set.range b)) :
    ∃ B : Module.Basis (Fin (Module.finrank ℝ (faceDirection v base))) ℝ (faceDirection v base),
      (∀ j, faceShift v base j ∈ Submodule.span ℤ (Set.range B)) ∧
      ∀ k : ℕ,
      Nat.card {x : Submodule.span ℤ (Set.range B) //
        (x : faceDirection v base) ∈ (k:ℝ) • convexHull ℝ (Set.range (faceShift v base))} =
      Nat.card {x : Submodule.span ℤ (Set.range b) //
        (x : E) ∈ (k:ℝ) • convexHull ℝ (Set.range v)} := by
  classical
  obtain ⟨B,hB⟩ := face_lattice_basis b v base hv
  let W := faceDirection v base
  let L := Submodule.span ℤ (Set.range b)
  let L' := Submodule.span ℤ (Set.range B)
  let T : W →ᵃ[ℝ] E := W.subtype.toAffineMap + AffineMap.const ℝ W (v base)
  have he (x : W) : T x = (x : E) + v base := rfl
  have hv' (j : J) : T (faceShift v base j) = v j := by
    rw [he]
    change v j - v base + v base = v j
    exact sub_add_cancel _ _
  have hHull : T '' convexHull ℝ (Set.range (faceShift v base)) = convexHull ℝ (Set.range v) := by
    rw [T.image_convexHull, ← Set.range_comp]
    have hh : (T : W → E) ∘ faceShift v base = v := funext hv'
    rw [hh]
  refine ⟨B,fun j => (hB _).mpr (by simpa only [← he, hv'] using hv j),?_⟩
  intro k
  have hanchor : (k : ℝ) • v base ∈ L := by
    rw [Nat.cast_smul_eq_nsmul]
    exact L.nsmul_mem (hv base) _
  have hlat (x : W) : x ∈ L' ↔ (x:E) + (k:ℝ) • v base ∈ L := by
    constructor
    · intro hx
      have hx' := L.sub_mem ((hB x).mp hx) (hv base)
      rw [add_sub_cancel_right] at hx'
      exact L.add_mem hx' hanchor
    · intro hx
      have hx' := L.sub_mem hx hanchor
      rw [add_sub_cancel_right] at hx'
      exact (hB x).mpr (L.add_mem hx' (hv base))
  let A := {x : L' // (x : W) ∈ (k:ℝ) • convexHull ℝ (Set.range (faceShift v base))}
  let C := {x : L // (x : E) ∈ (k:ℝ) • convexHull ℝ (Set.range v)}
  let φ (x : A) : C := by
    refine ⟨⟨(x.val.val:E) + (k:ℝ) • v base, (hlat x.val.val).mp x.val.property⟩, ?_⟩
    obtain ⟨y,hy,hy'⟩ := x.property
    have H : T y ∈ convexHull ℝ (Set.range v) := by rw [← hHull]; exact ⟨y,hy,rfl⟩
    refine ⟨T y,H,?_⟩
    change (k:ℝ) • y = x.val.val at hy'
    change (k:ℝ) • T y = (x.val.val:E) + (k:ℝ) • v base
    rw [← hy',he, smul_add]
    rfl
  have hinj : Function.Injective φ := by
    intro x y H
    have H' := congrArg (fun z : C => (z.val:E)) H
    change (x.val.val:E) + (k:ℝ) • v base = (y.val.val:E) + (k:ℝ) • v base at H'
    exact Subtype.ext (Subtype.ext (Subtype.ext (add_right_cancel H')))
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨y,hy,hy'⟩ := z.property
    rw [← hHull] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    have H : ((k:ℝ) • x : W) ∈ L' := by
      apply (hlat _).mpr
      change (k:ℝ) • y = (z.val:E) at hy'
      have hh : ((k:ℝ) • x : W).val + (k:ℝ) • v base = (k:ℝ) • T x := by
        rw [he, smul_add]
        rfl
      rw [hh, hxy, hy']
      exact z.val.property
    let i : A := ⟨⟨(k:ℝ) • x,H⟩,⟨x,hx,rfl⟩⟩
    refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
    change (k:ℝ) • (x:E) + (k:ℝ) • v base = (z.val:E)
    rw [← smul_add, ← he, hxy]
    exact hy'
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj,hsurj⟩)

#print axioms face_lattice_basis
#print axioms face_lattice_counts
end KiwiLean.Wave1_1


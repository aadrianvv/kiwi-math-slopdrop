import KiwiLean.R404.FiniteBernoulliBKOR
import KiwiLean.R404.TriangularCylinderHarris

/-! R404: finite-cylinder BK on the actual full triangular site law.
Witnesses may be arbitrary subsets of the lattice. When the event reads
finitely many sites, restricting a witness to those sites suffices. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace KiwiLean.R404.Triangular

/-- Replace all colors in the declared finite reading window, retaining
the original exterior. The definition does not need a finiteness proof. -/
def patchWindowColors (U : Set Site) (b : U → Bool) (ω : Config) : Config :=
  fun x => if h : x ∈ U then b ⟨x, h⟩ else ω x

theorem patchWindowColors_eqOn {U : Set Site} {W : Set Site} {ω : Config} {b : U → Bool}
    (h : Set.EqOn b (readColors U ω) (Subtype.val ⁻¹' W)) :
    Set.EqOn (patchWindowColors U b ω) ω W := by
  intro x hx
  by_cases hxU : x ∈ U
  · simpa only [patchWindowColors, dite_eq_left hxU, readColors] using
      h (x := (⟨x, hxU⟩ : U)) hx
  · simp [patchWindowColors, hxU]

private def readCylinderEvent (U : Set Site) (E : Set Config) : Set (U → Bool) :=
  (fun b => patchWindowColors U b (fun _ => false)) ⁻¹' E

private theorem readCylinderEvent_preimage {U : Set Site} {E : Set Config} (h : ReadsColors U E) :
    E = readColors U ⁻¹' readCylinderEvent U E := by
  ext ω
  apply h
  intro x hx
  simp [patchWindowColors, readColors, hx]

private theorem readCylinderEvent_increasing (U : Set Site) {E : Set Config}
    (h : IncreasingColors E) : IncreasingColors (readCylinderEvent U E) := by
  intro a b hb hba
  apply h hb
  intro x hx
  by_cases hxU : x ∈ U
  · simp only [patchWindowColors, dite_eq_left hxU] at hx ⊢
    exact hba _ hx
  · simp [patchWindowColors, hxU] at hx

private theorem repeatedColorOccurrence_subset_readCylinder {U : Set Site} {E : Set Config}
    (h : ReadsColors U E) (n : ℕ) :
    repeatedColorOccurrence E n ⊆ readColors U ⁻¹' repeatedColorOccurrence (readCylinderEvent U E) n := by
  rintro ω ⟨W, hd, hW⟩
  refine ⟨fun i => Subtype.val ⁻¹' W i, fun i j hij => (hd hij).preimage Subtype.val, ?_⟩
  intro i b hb
  have H := hW i (patchWindowColors_eqOn hb)
  refine (h (ω := patchWindowColors U b ω)
    (ω' := patchWindowColors U b (fun _ => false)) ?_).mp H
  intro x hx
  simp [patchWindowColors, hx]

/-- Every repeated disjoint witness of a finite increasing triangular
site event obeys the actual Bernoulli BK bound at every p. -/
theorem siteLaw_BK_repeated (p : Set.Icc (0 : ℝ) 1) {U : Set Site} (hU : U.Finite)
    {E : Set Config} (read : ReadsColors U E) (inc : IncreasingColors E) (n : ℕ) :
    (siteLaw p).real (repeatedColorOccurrence E n) ≤ (siteLaw p).real E ^ n := by
  let _ : Fintype U := hU.fintype
  let F := readCylinderEvent U E
  have hmap (C : Set (U → Bool)) :
      (siteLaw p).real (readColors U ⁻¹' C) = (finiteColorLaw p).real C := by
    have hm := measurePreserving_readColors U p
    rw [← map_measureReal_apply hm.measurable (Set.to_countable _).measurableSet, hm.map_eq]
    rfl
  calc
    _ ≤ (siteLaw p).real (readColors U ⁻¹' repeatedColorOccurrence F n) :=
      measureReal_mono (repeatedColorOccurrence_subset_readCylinder read n)
    _ = (finiteColorLaw p).real (repeatedColorOccurrence F n) := hmap _
    _ ≤ (finiteColorLaw p).real F ^ n := finiteColorLaw_BK_repeated p (readCylinderEvent_increasing U inc) n
    _ = _ := by
      rw [← hmap]
      congr 1
      rw [← readCylinderEvent_preimage read]

#print axioms siteLaw_BK_repeated

end KiwiLean.R404.Triangular

import KiwiLean.R193CoveringCell
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Abel

/-!
# R193 §3 (8): Haar-volume bounds for the lattice-point count

A witnessed cover by lattice translates of \(rA\) yields a measurable
fundamental cell \(F\subseteq rA\). The finitely many cells with centres
in \(A\) contain \((1-r)A\) and lie in \((1+r)A\). Their disjoint union
has volume exactly the number of centres times the actual covolume.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Pointwise ENNReal BigOperators

noncomputable section

namespace KiwiLean.R193CoveringComparison

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)

private def centers (A : Set E) : Set L := (Subtype.val : L → E) ⁻¹' A

private def cellsOver (A F : Set E) : Set E := ⋃ z ∈ centers L A, z +ᵥ F

private theorem centers_image (A : Set E) :
    (Subtype.val : L → E) '' centers L A = A ∩ (L : Set E) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.property⟩
  · rintro ⟨hA, hL⟩
    exact ⟨⟨x, hL⟩, hA, rfl⟩

variable [NormedSpace ℝ E]

/-- The decisive pointwise deformation: a point of the smaller homothet
has a centre in \(A\), while a cell with centre in \(A\) cannot leave
the larger homothet. -/
private theorem cells_between_homothets {A F : Set E} {r : ℝ} (nonnegative : 0 ≤ r) (small : r ≤ 1)
    (convex : Convex ℝ A) (symmetric : ∀ x ∈ A, -x ∈ A)
    (cellSmall : F ⊆ r • A) (cellCover : ∀ y : E, ∃ z : L, z +ᵥ y ∈ F) :
    (1 - r) • A ⊆ cellsOver L A F ∧ cellsOver L A F ⊆ (1 + r) • A := by
  constructor
  · intro y hy
    obtain ⟨z, hz⟩ := cellCover y
    let f : E := z +ᵥ y
    have negativeCellPoint : -f ∈ r • A := by
      obtain ⟨u, hu, image⟩ := Set.mem_smul_set.mp (cellSmall hz)
      refine ⟨-u, symmetric u hu, ?_⟩
      change r • (-u) = -f
      exact (smul_neg r u).trans (congrArg Neg.neg image)
    have combined : y + (-f) ∈ (1 - r) • A + r • A :=
      Set.mem_add.mpr ⟨y, hy, -f, negativeCellPoint, rfl⟩
    rw [← convex.add_smul (sub_nonneg.mpr small) nonnegative, sub_add_cancel, one_smul] at combined
    have centre : -z ∈ centers L A := by
      change -(z : E) ∈ A
      have difference : y + (-f) = -(z : E) := by
        change y + -((z : E) + y) = -(z : E)
        abel
      rwa [difference] at combined
    apply Set.mem_iUnion.mpr
    refine ⟨-z, Set.mem_iUnion.mpr ⟨centre, Set.mem_vadd_set.mpr ⟨f, hz, ?_⟩⟩⟩
    change (-z) +ᵥ (z +ᵥ y) = y
    rw [← add_vadd, neg_add_cancel, zero_vadd]
  · intro y hy
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hy
    obtain ⟨zIn, tile⟩ := Set.mem_iUnion.mp hz
    obtain ⟨f, hf, rfl⟩ := Set.mem_vadd_set.mp tile
    rw [convex.add_smul zero_le_one nonnegative, one_smul]
    exact Set.mem_add.mpr ⟨(z : E), zIn, f, cellSmall hf, rfl⟩

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

private theorem centers_finite {A : Set E} (compact : IsCompact A) :
    (centers L A).Finite := by
  have pointsFinite : (A ∩ (L : Set E)).Finite := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete compact.isBounded ?_
    change IsClosed (L.toAddSubgroup : Set E)
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact AddSubgroup.isClosed_of_discreteTopology
  rw [← centers_image L A] at pointsFinite
  exact pointsFinite.of_finite_image Subtype.val_injective.injOn

variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]

private theorem measure_cellsOver {A F : Set E} (compact : IsCompact A)
    (fundamental : IsAddFundamentalDomain L F ν) :
    ν (cellsOver L A F) = ((A ∩ (L : Set E)).ncard : ℝ≥0∞) * ν F := by
  classical
  let _ : VAddInvariantMeasure L E ν := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E ν)
  let S := (centers_finite L compact).toFinset
  have hS : (S : Set L) = centers L A := (centers_finite L compact).coe_toFinset
  have tiling : (⋃ z ∈ S, z +ᵥ F) = cellsOver L A F := by
    simp only [cellsOver, ← Finset.mem_coe, hS]
  have counted : S.card = (A ∩ (L : Set E)).ncard := by
    rw [← centers_image L A, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_eq_toFinset_card _ (centers_finite L compact)).symm
  calc
    _ = ∑ z ∈ S, ν (z +ᵥ F) := by
      rw [← tiling]
      exact measure_biUnion_finset₀
        (fun _ _ _ _ different => fundamental.aedisjoint different)
        (fun z _ => fundamental.nullMeasurableSet_vadd z)
    _ = (S.card : ℝ≥0∞) * ν F := by simp only [measure_vadd, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [counted]

private theorem measureReal_smul_eq (A : Set E) {c : ℝ} (nonnegative : 0 ≤ c) :
    ν.real (c • A) = c ^ Module.finrank ℝ E * ν.real A := by
  change (ν (c • A)).toReal = c ^ Module.finrank ℝ E * (ν A).toReal
  rw [Measure.addHaar_smul_of_nonneg ν nonnegative, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg nonnegative _)]

variable [IsZLattice ℝ L]

/-- First prove the comparison with the count multiplied by the
covolume, before dividing by its strict positivity. -/
theorem volume_cmp_lattice_count_mul_covolume (A : Set E) {r : ℝ}
    (nonnegative : 0 ≤ r) (small : r ≤ 1) (compact : IsCompact A) (convex : Convex ℝ A)
    (symmetric : ∀ x ∈ A, -x ∈ A)
    (cover : ∀ y : E, ∃ z : L, y - (z : E) ∈ r • A) :
    (1 - r)^Module.finrank ℝ E * ν.real A ≤ ((A ∩ (L : Set E)).ncard : ℝ) * ZLattice.covolume L ν ∧
      ((A ∩ (L : Set E)).ncard : ℝ) * ZLattice.covolume L ν ≤ (1 + r)^Module.finrank ℝ E * ν.real A := by
  have toTranslate (y : E) : ∃ z : L, z +ᵥ y ∈ r • A := by
    obtain ⟨z, hz⟩ := cover y
    refine ⟨-z, ?_⟩
    change -(z : E) + y ∈ r • A
    rwa [add_comm, ← sub_eq_add_neg]
  obtain ⟨F, measurableF, cellSmall, cellCover⟩ :=
    R193CoveringCell.exists_measurable_cell_subset L (IsCompact.smul r compact).isClosed.measurableSet toTranslate
  have fundamental : IsAddFundamentalDomain L F ν :=
    IsAddFundamentalDomain.mk' measurableF.nullMeasurableSet cellCover
  obtain ⟨lowerSet, upperSet⟩ :=
    cells_between_homothets L nonnegative small convex symmetric cellSmall (fun y => (cellCover y).exists)
  have biggerFinite : ν ((1 + r) • A) ≠ ⊤ := (IsCompact.smul (1 + r) compact).measure_ne_top
  have cellsFinite : ν (cellsOver L A F) ≠ ⊤ :=
    ((measure_mono upperSet).trans_lt biggerFinite.lt_top).ne
  have actualVolume : ν.real (cellsOver L A F) =
      ((A ∩ (L : Set E)).ncard : ℝ) * ZLattice.covolume L ν := by
    rw [measureReal_def, measure_cellsOver L ν compact fundamental, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ← measureReal_def, ← ZLattice.covolume_eq_measure_fundamentalDomain L ν fundamental]
  have minusExact := measureReal_smul_eq ν A (sub_nonneg.mpr small)
  have plusExact := measureReal_smul_eq ν A (add_nonneg zero_le_one nonnegative)
  constructor
  · rw [← minusExact, ← actualVolume]
    exact ENNReal.toReal_mono cellsFinite (measure_mono lowerSet)
  · rw [← actualVolume, ← plusExact]
    exact ENNReal.toReal_mono biggerFinite (measure_mono upperSet)

/-- The exact inequality (8), for any witnessed covering parameter
\(0\le r\le1\), in any finite-dimensional real normed space with a
full-rank lattice and any additive Haar measure. -/
theorem lattice_count_between_scaled_volumes (A : Set E) {r : ℝ}
    (nonnegative : 0 ≤ r) (small : r ≤ 1) (compact : IsCompact A) (convex : Convex ℝ A)
    (symmetric : ∀ x ∈ A, -x ∈ A)
    (cover : ∀ y : E, ∃ z : L, y - (z : E) ∈ r • A) :
    (1 - r)^Module.finrank ℝ E * (ν.real A / ZLattice.covolume L ν) ≤ ((A ∩ (L : Set E)).ncard : ℝ) ∧
      ((A ∩ (L : Set E)).ncard : ℝ) ≤ (1 + r)^Module.finrank ℝ E * (ν.real A / ZLattice.covolume L ν) := by
  obtain ⟨smaller, larger⟩ :=
    volume_cmp_lattice_count_mul_covolume L ν A nonnegative small compact convex symmetric cover
  have positive := ZLattice.covolume_pos L ν
  constructor
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ positive).mpr smaller
  · rw [← mul_div_assoc]
    exact (le_div_iff₀ positive).mpr larger

#print axioms volume_cmp_lattice_count_mul_covolume
#print axioms lattice_count_between_scaled_volumes

end KiwiLean.R193CoveringComparison

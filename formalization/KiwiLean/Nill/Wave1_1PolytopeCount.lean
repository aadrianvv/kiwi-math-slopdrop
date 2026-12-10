import KiwiLean.Nill.Wave1_1SimplexChart
import KiwiLean.Nill.Wave1_1WidthTransport
import KiwiLean.Nill.Wave1_1VolumeTransport
import KiwiLean.Nill.Wave1_1RelativeCount
import Mathlib.Analysis.Convex.Topology

open MeasureTheory
open scoped InnerProductSpace ENNReal BigOperators Matrix
namespace KiwiLean.Wave1_1

set_option maxHeartbeats 2200000 in
/-- For every finite spanning convex lattice-polytope presentation, the
normalized lattice-point count has error at most a constant over the width.
The basis `lattice` fixes the actual ambient lattice. -/
noncomputable def polytopeCountConstant (n d : ℕ) : ℝ :=
  Real.sqrt (coverConstantSq d) * (2 * (2*(n:ℝ))) / (1/((n:ℝ)+1))^2 + 1

theorem polytope_lattice_count_width
    {E I F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [Fintype F]
    (b : OrthonormalBasis I ℝ E) (lattice : Module.Basis I ℝ E) (v : F → E)
    (hspan : ∃ s : Option I → F, Matrix.det
      (fun i j => i.elim (1 : ℝ) (fun k => b.repr (v (s j)) k) :
        Matrix (Option I) (Option I) ℝ) ≠ 0) :
    ∃ C > (0 : ℝ), C = polytopeCountConstant (Fintype.card I) (Module.finrank ℝ E) ∧ ∀ w ≥ C,
    ∀ counted : Finset (Submodule.span ℤ (Set.range lattice)).toAddSubgroup,
    (∀ i, i ∈ counted ↔ (i : E) ∈ convexHull ℝ (Set.range v)) →
    (∀ u ∈ integerDual (Submodule.span ℤ (Set.range lattice)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ convexHull ℝ (Set.range v), ∃ z ∈ convexHull ℝ (Set.range v),
        w ≤ ⟪u, y - z⟫_ℝ) →
    |(counted.card : ℝ) / (volume.real (convexHull ℝ (Set.range v)) /
      volume.real (ZSpan.fundamentalDomain lattice)) - 1| ≤
        (2 : ℝ) ^ (Module.finrank ℝ E) * (C/w) := by
  classical
  let d : ℝ := Fintype.card I
  let R : ℝ := 2*d
  let r : ℝ := (1/(d+1))^2
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let D := Real.sqrt (coverConstantSq (Module.finrank ℝ E)) * (2 * R)
  let C := D/r + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, rfl, ?_⟩
  intro w hw counted hcount hwidth
  have hw0 : 0 < w := hC.trans_le hw
  let δ := C / w
  have hδ : 0 < δ := div_pos hC hw0
  have hδ1 : δ ≤ 1 := (div_le_one hw0).mpr hw
  have hδbound : D / w ≤ δ * r := by
    have he : C*r = D+r := by dsimp [C]; field_simp [hr.ne']
    calc
      D / w ≤ (D+r)/w := div_le_div_of_nonneg_right (by linarith) hw0.le
      _ = δ*r := by rw [← he]; dsimp [δ]; ring
  let P := convexHull ℝ (Set.range v)
  obtain ⟨T, p, hin, hout⟩ := finite_polytope_normalized_chart b v hspan
  let fₐ : E →ᵃ[ℝ] E := T.toLinearMap.toAffineMap - AffineMap.const ℝ E p
  let K := fₐ '' P
  have hK : Convex ℝ K := (convex_convexHull ℝ _).affine_image fₐ
  let f := T.toLinearMap.restrictScalars ℤ
  let L := Submodule.span ℤ (Set.range lattice)
  let L' := Submodule.span ℤ (Set.range (lattice.map T))
  have hspanmap : f '' Set.range lattice = Set.range (lattice.map T) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨lattice i, ⟨i, rfl⟩, rfl⟩
  have hmap : L.map f = L' := (Submodule.map_span f _).trans (congrArg (Submodule.span ℤ) hspanmap)
  let e : L ≃ₗ[ℤ] L' := (Submodule.equivMapOfInjective f T.injective L).trans
    (LinearEquiv.ofEq _ _ hmap)
  let e' : L.toAddSubgroup ↪ L'.toAddSubgroup := e.toEquiv.toEmbedding
  let counted' := counted.map e'
  have he (i : L.toAddSubgroup) : (e' i : E) = T i := rfl
  have hcount' (j : L'.toAddSubgroup) : j ∈ counted' ↔ (j : E) - p ∈ K := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, (hcount i).mp hi, by change T (i:E) - p = (e' i:E) - p; rw [he]⟩
    · rintro ⟨y, hy, hj⟩
      let i := e.symm j
      have hij : e' i = j := e.apply_symm_apply j
      have hTy : T y = T (i : E) := by
        change T y - p = (j:E) - p at hj
        rw [← hij, he] at hj
        simpa only [sub_add_cancel] using congrArg (fun z : E => z+p) hj
      exact ⟨i, (hcount i).mpr (T.injective hTy ▸ hy), hij⟩
  have hwidth' := transport_width_witnesses lattice T P p w hwidth
  have Z := basis_relative_count (lattice.map T) p K counted' R w r δ hR hw0 hr
    hδ hδ1 hK hcount' hout hin hwidth' hδbound
  have hTm : MeasurableSet (T '' P) := by
    have hP : IsCompact P := (Set.finite_range v).isCompact_convexHull ℝ
    exact (hP.image T.toLinearMap.continuous_of_finiteDimensional).measurableSet
  have heq := affine_image_normalized_volume lattice T p P hTm
  change volume.real K / volume.real (ZSpan.fundamentalDomain (lattice.map T)) =
    volume.real P / volume.real (ZSpan.fundamentalDomain lattice) at heq
  rw [heq] at Z
  simpa only [counted', Finset.card_map] using Z

#print axioms polytope_lattice_count_width
end KiwiLean.Wave1_1


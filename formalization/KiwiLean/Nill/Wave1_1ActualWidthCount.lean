import KiwiLean.Nill.Wave1_1PolytopeCount
import KiwiLean.Nill.Wave1_1FullSpanWitness
import KiwiLean.Nill.Wave1_1OrdinaryActual
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open Set MeasureTheory
open scoped Pointwise InnerProductSpace
namespace KiwiLean.Wave1_1

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem convexHull_scale_range (v : J → E) (t : ℝ) :
    convexHull ℝ (range (fun j => t • v j)) = t • convexHull ℝ (range v) := by
  rw [← convexHull_smul]
  congr 1
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact ⟨v i,⟨i,rfl⟩,rfl⟩,
    by rintro ⟨y,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem scaled_hull_full_span [Nonempty J] (v : J → E) {t : ℝ} (ht : t ≠ 0)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    vectorSpan ℝ (convexHull ℝ (range (fun j => t • v j))) = ⊤ := by
  let a := Classical.choice (inferInstance : Nonempty J)
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,
    vectorSpan_range_eq_span_range_vsub_right ℝ _ a]
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,
    vectorSpan_range_eq_span_range_vsub_right ℝ _ a] at hspan
  simp only [vsub_eq_sub,← smul_sub] at *
  have he : range (fun i => t • (v i-v a)) = t • range (fun i => v i-v a) := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩,
      by rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩⟩
  rw [he,Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr ht)]
  exact hspan

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem integral_full_hull_has_unit_width [Nonempty J] (A : Module.Basis I ℝ E) (v : J → E)
    (hA : ∀ i, v i ∈ Submodule.span ℤ (range A))
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∀ u ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ convexHull ℝ (range v), ∃ z ∈ convexHull ℝ (range v), 1 ≤ ⟪u,y-z⟫_ℝ := by
  classical
  intro u hu hu0
  by_contra! H
  let a := Classical.choice (inferInstance : Nonempty J)
  have memV (i : J) : v i ∈ convexHull ℝ (range v) := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hz (i : J) : ⟪u,v i-v a⟫_ℝ = 0 := by
    obtain ⟨k,hk⟩ := hu _ ((Submodule.span ℤ (range A)).sub_mem (hA i) (hA a))
    have h1 := H _ (memV i) _ (memV a)
    have h2 := H _ (memV a) _ (memV i)
    rw [show v a-v i = -(v i-v a) by abel,inner_neg_right,hk] at h2
    rw [hk] at h1 ⊢
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -k < 1 := by exact_mod_cast h2
    have h0 : k = 0 := by omega
    simp [h0]
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,
    vectorSpan_range_eq_span_range_vsub_right ℝ _ a] at hspan
  let f := (innerSL ℝ u).toLinearMap
  have hf : (⊤ : Submodule ℝ E) ≤ f.ker := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  exact (inner_self_ne_zero.mpr hu0) (hf (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ E)))

noncomputable def relativeLatticeVolume (A : Module.Basis I ℝ E) (P : Set E) : ℝ :=
  volume.real P / volume.real (ZSpan.fundamentalDomain A)

omit [FiniteDimensional ℝ E] in
noncomputable def latticePointCount (A : Module.Basis I ℝ E) (P : Set E) : ℕ :=
  Nat.card {x : Submodule.span ℤ (range A) // (x:E) ∈ P}

omit [FiniteDimensional ℝ E] in
omit [MeasurableSpace E] [BorelSpace E] in
theorem latticePointCount_coeff_series (A : Module.Basis I ℝ E) (P : Set E) (n : ℕ) :
    (PowerSeries.coeff n) (countSeries A P) = (latticePointCount A ((n:ℝ) • P) : ℝ) := by
  simp [countSeries,latticePointCount]

/-- The dimension-only count error for an actual polytope and all its
positive dilations. -/
theorem actual_width_count_dilate [Fintype I] [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [Fintype J] [Nonempty J] (b : OrthonormalBasis I ℝ E) (A : Module.Basis I ℝ E) (v : J → E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    {w : ℝ} (_hw : 0 < w)
    (hwidth : ∀ u ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ convexHull ℝ (range v), ∃ z ∈ convexHull ℝ (range v), w ≤ ⟪u,y-z⟫_ℝ)
    (n : ℕ) (hn : 0 < n)
    (hbig : polytopeCountConstant (Fintype.card I) (Module.finrank ℝ E) ≤ (n:ℝ)*w) :
    |(latticePointCount A ((n:ℝ) • convexHull ℝ (range v)) : ℝ) /
      ((n:ℝ)^(Module.finrank ℝ E) * relativeLatticeVolume A (convexHull ℝ (range v))) - 1| ≤
      (2:ℝ)^(Module.finrank ℝ E) *
        (polytopeCountConstant (Fintype.card I) (Module.finrank ℝ E) / ((n:ℝ)*w)) := by
  classical
  let P := convexHull ℝ (range v)
  let Z := (n:ℝ) • P
  let M := Submodule.span ℤ (range A)
  let wv (i : J) := (n:ℝ) • v i
  have he : convexHull ℝ (range wv) = Z := convexHull_scale_range v n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsf := scaled_hull_full_span v hn'.ne' hspan
  have hb := exists_nondegenerate_vertex_matrix b wv hsf
  let S : Set M := {x | (x:E) ∈ Z}
  have hS : S.Finite := finite_lattice_points_of_bounded A
    (((finite_range v).isCompact_convexHull ℝ).image (continuous_const_smul (n:ℝ))).isBounded
  have Hvol : relativeLatticeVolume A Z = (n:ℝ)^(Module.finrank ℝ E) * relativeLatticeVolume A P := by
    simp only [relativeLatticeVolume,Z,Measure.real,Measure.addHaar_smul_of_nonneg volume hn'.le,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hn'.le _),mul_div_assoc]
  obtain ⟨C,_,hC,hL⟩ := polytope_lattice_count_width b A wv hb
  have hZ : ∀ u ∈ integerDual M.toAddSubgroup, u ≠ 0 →
      ∃ y ∈ convexHull ℝ (range wv), ∃ z ∈ convexHull ℝ (range wv), (n:ℝ)*w ≤ ⟪u,y-z⟫_ℝ := by
    intro u hu hu0
    obtain ⟨y,hy,z,hz,h⟩ := hwidth u hu hu0
    rw [he]
    refine ⟨(n:ℝ) • y,⟨y,hy,rfl⟩,(n:ℝ) • z,⟨z,hz,rfl⟩,?_⟩
    rw [← smul_sub,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left h hn'.le
  have H := hL ((n:ℝ)*w) (hC.symm ▸ hbig) hS.toFinset
    (by intro i; rw [hS.mem_toFinset,he]; rfl) hZ
  have hCard : latticePointCount A Z = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
  rw [hC,he,← hCard] at H
  change |(latticePointCount A Z : ℝ) / relativeLatticeVolume A Z - 1| ≤ _ at H
  rw [Hvol] at H
  exact H

#print axioms integral_full_hull_has_unit_width
#print axioms actual_width_count_dilate
end KiwiLean.Wave1_1

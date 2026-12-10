import KiwiLean.Nill.Wave1_1FacetLatticeCount
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Filter MeasureTheory
open scoped Pointwise Topology
namespace KiwiLean.Wave1_1

/-- In standard integer coordinates, lattice counts divided by n^d tend
to Lebesgue volume without any covolume factor. -/
theorem integerPiCount_tendsto_volume {d : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (v : J → Fin d → ℝ) (hZ : ∀ j i, ∃ k : ℤ, v j i = k)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    Tendsto (fun n : ℕ => (integerPiCount d (convexHull ℝ (range v)) n : ℝ) / (n:ℝ)^d)
      atTop (𝓝 (volume.real (convexHull ℝ (range v)))) := by
  classical
  by_cases hzero : d = 0
  · subst d
    let P := convexHull ℝ (range v)
    have hP : P = univ := by
      obtain ⟨j⟩ := (inferInstance : Nonempty J)
      exact Set.eq_univ_of_forall (fun x => Subsingleton.elim (v j) x ▸ subset_convexHull ℝ _ ⟨j,rfl⟩)
    have hCount (n : ℕ) : integerPiCount 0 P n = 1 := by
      let X := {x : Fin 0 → ℤ // (fun i => (x i:ℝ)) ∈ (n:ℝ) • P}
      have : Unique X := ⟨⟨⟨0,⟨0,by simp [hP],Subsingleton.elim _ _⟩⟩⟩,fun _ => Subsingleton.elim _ _⟩
      change Nat.card X = 1
      simp
    have hVol : volume.real P = 1 := by
      rw [hP,measureReal_def,Measure.volume_pi_eq_dirac 0]
      simp
    change Tendsto (fun n : ℕ => (integerPiCount 0 P n : ℝ)/(n:ℝ)^0) atTop (𝓝 (volume.real P))
    simpa only [hCount,Nat.cast_one,pow_zero,div_one,hVol] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  · let E := EuclideanSpace ℝ (Fin d)
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let toR : E ≃ₗ[ℝ] (Fin d → ℝ) := b.toBasis.equivFun
    let w (j : J) := toR.symm (v j)
    have hw : ∀ j, w j ∈ Submodule.span ℤ (range b.toBasis) := by
      intro j
      apply (b.toBasis.mem_span_iff_repr_mem ℤ _).mpr
      intro i
      obtain ⟨k,hk⟩ := hZ j i
      refine ⟨k,?_⟩
      have h : toR (w j) i = v j i := congrFun (toR.apply_symm_apply (v j)) i
      change (algebraMap ℤ ℝ) k = toR (w j) i
      simpa [algebraMap_int_eq] using hk.symm.trans h.symm
    have eRange : toR '' range w = range v := by
      rw [← range_comp]
      simp [w,Function.comp_def]
    have hEq : toR '' convexHull ℝ (range w) = convexHull ℝ (range v) := by
      exact (toR.toLinearMap.image_convexHull (range w)).trans (congrArg (convexHull ℝ) eRange)
    have hWs : vectorSpan ℝ (convexHull ℝ (range w)) = ⊤ := by
      apply (Submodule.map_injective_of_injective toR.injective)
      have H : Submodule.map toR.toLinearMap (vectorSpan ℝ (convexHull ℝ (range w))) =
          vectorSpan ℝ (toR '' convexHull ℝ (range w)) :=
        AffineMap.map_vectorSpan toR.toLinearMap.toAffineMap
      rw [H,hEq,hspan,Submodule.map_top,LinearEquiv.range]
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hzero)
    have H := lattice_count_scaled_converges_to_volume b b.toBasis w hw hWs
    have hd : Module.finrank ℝ E = d := by rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]
    have hv : relativeLatticeVolume b.toBasis (convexHull ℝ (range w)) =
        volume.real (convexHull ℝ (range v)) :=
      (lattice_volume_in_coordinates b.toBasis _ ((finite_range w).isCompact_convexHull ℝ).measurableSet.nullMeasurableSet).symm.trans
        (congrArg volume.real hEq)
    rw [hd,hv] at H
    have hcount (n : ℕ) : latticePointCount b.toBasis ((n:ℝ) • convexHull ℝ (range w)) =
        integerPiCount d (convexHull ℝ (range v)) n := by
      let L := Submodule.span ℤ (range b.toBasis)
      let L' := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin d)))
      have he (x : E) : x ∈ L ↔ toR x ∈ L' := by
        rw [b.toBasis.mem_span_iff_repr_mem ℤ x,(Pi.basisFun ℝ _).mem_span_iff_repr_mem ℤ (toR x)]
        rfl
      let e := toR.toEquiv.subtypeEquiv he
      have hsc : toR '' ((n:ℝ) • convexHull ℝ (range w)) = (n:ℝ) • convexHull ℝ (range v) := by
        rw [← hEq]
        ext x
        constructor
        · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
          exact ⟨toR y,⟨y,hy,rfl⟩,(map_smul toR _ _).symm⟩
        · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
          exact ⟨(n:ℝ) • y,⟨y,hy,rfl⟩, map_smul toR _ _⟩
      have he' (x : L) : (x:E) ∈ (n:ℝ) • convexHull ℝ (range w) ↔
          (e x : Fin d → ℝ) ∈ (n:ℝ) • convexHull ℝ (range v) := by
        rw [← hsc]
        exact ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨y,hy,h⟩; have H : y = (x:E) := toR.injective h; rw [← H]; exact hy⟩
      exact (Nat.card_congr (e.subtypeEquiv he')).trans (standard_relative_count_eq_integerPiCount _ n)
    simpa only [hcount] using H

#print axioms integerPiCount_tendsto_volume
end KiwiLean.Wave1_1

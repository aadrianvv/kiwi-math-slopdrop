import KiwiLean.Nill.Wave1_1ZeroModel
import KiwiLean.Nill.Wave1_1UniformCountCap

open Set MeasureTheory
open scoped Pointwise
namespace KiwiLean.Wave1_1

theorem standard_model_small_count_cap (d D : ℕ) :
    ∃ C > (0:ℝ), ∀ {count : ℕ → ℕ} (M : StandardLatticeModel d count),
      ∀ n ≤ D, (count n : ℝ) ≤ C * M.vol := by
  classical
  by_cases hd : d = 0
  · subst d
    refine ⟨1,one_pos,?_⟩
    intro count M n _
    rw [zero_dimensional_model_volume,one_mul,← M.counts]
    let U := {x : Fin 0 → ℤ // (fun i => (x i:ℝ)) ∈
      (n:ℝ) • convexHull ℝ (M.vertices : Set (Fin 0 → ℝ))}
    have : Subsingleton U := inferInstance
    have hh := Nat.card_le_card_of_injective (fun _ : U => ()) (fun x y _ => Subsingleton.elim x y)
    have H : Nat.card U ≤ 1 := by simpa using hh
    exact_mod_cast H
  · let b := EuclideanSpace.basisFun (Fin d) ℝ
    let R := b.toBasis.equivFun
    let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨C,hC,H⟩ := width_independent_small_count_cap b D
    refine ⟨C,hC,?_⟩
    intro count M n hn
    let : Nonempty M.vertices := M.nonempty.to_subtype
    let v (j : M.vertices) := R.symm j.val
    let P := convexHull ℝ (range v)
    have hr : R '' range v = M.vertices := by
      ext x
      constructor
      · rintro ⟨_,⟨j,rfl⟩,rfl⟩
        simp [v]
      · intro hx
        exact ⟨v ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,R.apply_symm_apply _⟩
    have hP : R '' P = convexHull ℝ (M.vertices : Set (Fin d → ℝ)) :=
      (R.toLinearMap.image_convexHull _).trans (congrArg (convexHull ℝ) hr)
    have hSpan : vectorSpan ℝ P = ⊤ := by
      apply (Submodule.map_injective_of_injective R.injective)
      have HH := AffineMap.map_vectorSpan R.toLinearMap.toAffineMap (s := P)
      change (vectorSpan ℝ P).map R.toLinearMap = vectorSpan ℝ (R '' P) at HH
      rw [HH,hP,M.fullSpan,Submodule.map_top,LinearEquiv.range]
    have hZ (j : M.vertices) : v j ∈ Submodule.span ℤ (range b.toBasis) := by
      apply (b.toBasis.mem_span_iff_repr_mem ℤ _).mpr
      intro i
      obtain ⟨z,hz⟩ := M.integral j.val j.property i
      refine ⟨z,?_⟩
      change (algebraMap ℤ ℝ) z = R (v j) i
      rw [R.apply_symm_apply]
      simpa [algebraMap_int_eq] using hz.symm
    have hVol : relativeLatticeVolume b.toBasis P = M.vol :=
      (lattice_volume_in_coordinates b.toBasis _ ((finite_range v).isCompact_convexHull ℝ).measurableSet.nullMeasurableSet).symm.trans
        (congrArg volume.real hP)
    have hc : latticePointCount b.toBasis ((n:ℝ) • P) = count n := by
      exact ((coordinates_preserve_pi_count b.toBasis P n).symm.trans
        (congrArg (fun F => integerPiCount d F n) hP)).trans (M.counts n)
    have HH := H b.toBasis v hZ hSpan n hn
    change (latticePointCount b.toBasis ((n:ℝ) • P):ℝ) ≤ C*relativeLatticeVolume b.toBasis P at HH
    rwa [hc,hVol] at HH

#print axioms standard_model_small_count_cap
end KiwiLean.Wave1_1

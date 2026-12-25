import KiwiLean.Nill.Wave1_1ActualRootTheorem
import KiwiLean.Nill.Wave1_1ActualAsymptotic
import KiwiLean.Nill.Wave1_1SharpWidth

open Set MeasureTheory Polynomial
open scoped Pointwise InnerProductSpace PowerSeries Polynomial
namespace KiwiLean.Wave1_1

theorem wave1_1_ranked_closure :
    (∀ {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [Fintype J] [Nonempty J] {d : ℕ}
      (_b : OrthonormalBasis (Fin (d+1)) ℝ E) (A : Module.Basis (Fin (d+1)) ℝ E)
      (v : J → E) (_hA : ∀ j, v j ∈ Submodule.span ℤ (range A))
      (_hS : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
      [Fintype (exposedFaceSet (convexHull ℝ (range v)))]
      {w : ℝ} (_hw : 0 < w) (_hb : polytopeCountConstant (d+1) (d+1) ≤ w)
      (_hwidth : ∀ u ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup, u ≠ 0 →
        ∃ y ∈ convexHull ℝ (range v), ∃ z ∈ convexHull ℝ (range v), w ≤ ⟪u,y-z⟫_ℝ),
      ∀ j ≤ d+1,
        |(actualLocalEhrhart A (convexHull ℝ (range v))).coeff j /
            relativeLatticeVolume A (convexHull ℝ (range v)) -
          (shiftedEulerian (d+1)).coeff j| ≤
        W1_1_local_error_constant (d+1)/w) ∧
    (∀ {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [Fintype J] [Nonempty J] (d : ℕ),
      ∃ W > (0:ℝ), ∀ (_b : OrthonormalBasis (Fin (d+1)) ℝ E)
        (A : Module.Basis (Fin (d+1)) ℝ E) (v : J → E)
        (_hA : ∀ j, v j ∈ Submodule.span ℤ (range A))
        (_hs : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
        [Fintype (exposedFaceSet (convexHull ℝ (range v)))],
      (∀ u ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup, u ≠ 0 →
        ∃ y ∈ convexHull ℝ (range v), ∃ z ∈ convexHull ℝ (range v), W ≤ ⟪u,y-z⟫_ℝ) →
      let p := actualLocalEhrhart A (convexHull ℝ (range v))
      (∀ j, 0 < j → j ≤ d+1 → 0 < p.coeff j) ∧
        p.roots.card = d+1 ∧ p.roots.Nodup ∧ 0 ∈ p.roots ∧ ∀ x ∈ p.roots, x ≤ 0) ∧
    (∀ {d m : ℕ}, 0 < d → 2 ≤ m →
      let P := convexHull ℝ (range (scaledSimplexVertex (d := d) (m:ℝ)))
      let : Fintype (exposedFaceSet P) := (exposedFaceSet_finite (finite_range _)).fintype
      let A := Pi.basisFun ℝ (Fin d)
      let p := actualLocalEhrhart A P
      let V := (ordinaryNumerator A P).eval 1
      PiIntegralWidthAtLeast P m ∧ (∀ w, PiIntegralWidthAtLeast P w → w ≤ m) ∧
      V = (m:ℝ)^d ∧
      ∃ j ≤ d, 1/(((d:ℝ)+1)*m) ≤
        |p.coeff j/V - (shiftedEulerian d).coeff j/(d.factorial:ℝ)|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E J _ _ _ _ _ _ _ d b A v hA hS _ w hw hb hwidth j hj
    exact actual_local_ehrhart_width_asymptotic (E := E) (J := J)
      b A v hA hS hw hb hwidth j hj
  · intro E J _ _ _ _ _ _ _ d
    exact local_ehrhart_real_roots_large_width (R := E) (J := J) d
  · intro d m hd hm
    dsimp only
    exact local_ehrhart_inverse_width_is_sharp hd hm

#print axioms actual_local_ehrhart_width_asymptotic
#print axioms local_ehrhart_real_roots_large_width
#print axioms local_ehrhart_inverse_width_is_sharp
#print axioms wave1_1_ranked_closure

end KiwiLean.Wave1_1

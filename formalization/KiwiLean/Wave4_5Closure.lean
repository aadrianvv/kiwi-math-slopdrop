import KiwiLean.Wave4_5SpernerSupport.KuhnBounds

namespace KiwiLean.Wave4_5

open Set Finset InnerProductSpace

theorem wave4_5_ranked_closure :
    (∀ {V E : Type*} [LinearOrder V]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {d : ℕ} [Fact (Module.finrank ℝ E = d)]
      (b : Module.Basis (Fin d) ℝ E) (o : Orientation ℝ E (Fin d))
      (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
      (_hK : K.space = homRegion d) (e : (Fin d → ℝ) ↪ V)
      (p : V → Fin (d+1) → ℝ) (_hp : ∀ x, p (e x) = homBary d x)
      (l : V → Fin (d+1)) (_hS : ∀ v, p v (l v) ≠ 0)
      (δ : (Fin (d+1) → V) → ℝ) (D : ℝ) (_hD : 0 < D)
      (_hδ : ∀ w ∈ regionOrderedCells K hfin (d+1) e, 0 ≤ δ w)
      (_hx : ∀ w ∈ regionOrderedCells K hfin (d+1) e, ∀ i : Fin d,
        ‖baryPoint b (p (w i.succ)) - baryPoint b (p (w 0))‖ ≤ δ w)
      (_hy : ∀ a z : Fin (d+1), ‖baryPoint b (unitLabel a) - baryPoint b (unitLabel z)‖ ≤ D)
      (r : ℕ) (_hr : r ≤ d),
      o.volumeForm b / D^r ≤
        ∑ w ∈ (regionOrderedCells K hfin (d+1) e).filter
          (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card), δ w ^ (d-r)) ∧
    (∀ {d q : ℕ} (_hd : 0 < d) (hq : 0 < q)
      (l : (Fin d → ℝ) → Fin (d+1))
      (_hl : ∀ x ∈ (sourceGridComplex d hq).vertices, 0 < homBary d x (l x))
      (r : ℕ) (_hr : r ≤ d),
      (Real.sqrt (d+1:ℝ) / ((Real.sqrt 2)^r * (2 * Real.sqrt (d+1:ℝ))^(d-r))) *
        (q:ℝ)^(d-r) ≤
        ((sourceGridTop d hq).filter
          (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card)).card) ∧
    (∀ {d q : ℕ} (hq : 0 < q) (r : ℕ) (_hr : r ≤ d),
      ((sourceGridTop d hq).filter (fun w => r <
        (colorSet (firstPositiveColor (w 0))
          (fun i : Fin d => firstPositiveColor (w i.succ))).card)).card
        ≤ d.factorial * q^(d-r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V E _ _ _ _ d _ b o K hfin hK e p hp l hS δ D hD hδ hx hy r hr
    exact geometric_sperner_weighted_diameter b o K hfin hK e p hp l hS δ D hD hδ hx hy r hr
  · intro d q hd hq l hl r hr
    exact sourceGrid_multicolor_lower_bound hd hq l hl r hr
  · intro d q hq r hr
    exact sourceGrid_firstColor_upper_bound hq r hr

#print axioms geometric_sperner_weighted_diameter
#print axioms sourceGrid_multicolor_lower_bound
#print axioms sourceGrid_firstColor_upper_bound
#print axioms wave4_5_ranked_closure

end KiwiLean.Wave4_5

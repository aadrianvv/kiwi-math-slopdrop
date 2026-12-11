module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerF0Scaling
public import KiwiLean.SpeyerP2aFullSupport.SpeyerQuadraticLowRank

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def pvToBi : ℝ[X] →+* BiPoly :=
  eval₂RingHom ((C : ℝ[X] →+* BiPoly).comp (C : ℝ →+* ℝ[X])) (1-uu*vv)

theorem eval_pvToBi (u v : ℝ) (P : ℝ[X]) :
    evalBi u v (pvToBi P) = P.eval (1-u*v) := by
  change evalBi u v (P.eval₂ _ _) = _
  rw [hom_eval₂]
  have H : (evalBi u v).comp ((C : ℝ[X] →+* BiPoly).comp (C : ℝ →+* ℝ[X])) = RingHom.id ℝ := by
    ext x
    exact evalBi_realBi u v x
  rw [H]
  simp only [map_sub,map_one,map_mul,evalBi_uu,evalBi_vv]
  rfl

theorem f0Bi_eq_H {n : ℕ} (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ) (hN : ∀ i, M.IsNonloop i)
    (hC : ∀ i, ¬M.IsColoop i) :
    f0Bi T M = pvToBi (classicalHPoly M (fun i => (T i : ℝ))) := by
  let P := f0Bi T M
  let Q := pvToBi (classicalHPoly M (fun i => (T i : ℝ)))
  apply evalBi_ext
  intro u
  have E : P.map (evalRingHom u) = Q.map (evalRingHom u) := by
    apply eq_of_infinite_eval_eq
    have H := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).sdiff (Set.finite_singleton 0)
    apply H.mono
    intro v hv
    have hv0 : v ≠ 0 := by simpa using hv.2
    have G : evalBi u v P = evalBi u v Q := by
      change evalBi u v (f0Bi T M) = evalBi u v (pvToBi _)
      rw [f0Bi_eval T hT M hM, eval_pvToBi, classicalHPoly_evaluate M hM hC T hT]
      have hZ : -1/v ≠ (0:ℝ) := div_ne_zero (by norm_num) hv0
      have K := classicalF0_scaling T hT M hM hN hC (Units.mk0 (-1/v) hZ) u v
      change _ = classicalF0 T hT M hM (u/(-1/v)) (v*(-1/v)) at K
      rw [show v*(-1/v) = -1 by field_simp,show u/(-1/v) = (1-u*v)-1 by field_simp; ring] at K
      exact K
    simpa [evalBi, eval₂_map, eval] using G
  intro v
  have Hv := congrArg (Polynomial.eval v) E
  simpa [evalBi, eval₂_map, eval] using Hv

#print axioms f0Bi_eq_H
end KiwiLean.Speyer.Structure

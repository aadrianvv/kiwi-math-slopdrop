module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerFinkSpeyerReplay
public import KiwiLean.SpeyerP2aFullSupport.SpeyerDiagonalCut

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

theorem classicalF0_eq_ordered {n : ℕ} (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ) (u v : ℝ) :
    classicalF0 T hT M hM u v =
      ∑ s : FinOrder (n+2), orderedHilbert (torusScalar T) s *
        exteriorWeight T u v (greedyPrefixSet M s (n+2)) := by
  rw [classicalF0,weighted_basisHilbert_sum]

theorem classicalF0_scaling {n : ℕ} (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ) (hN : ∀ i, M.IsNonloop i)
    (hC : ∀ i, ¬M.IsColoop i) (z : ℝˣ) (u v : ℝ) :
    classicalF0 T hT M hM u v = classicalF0 T hT M hM (u/(z:ℝ)) (v*(z:ℝ)) := by
  let U (i : Fin (n+2)) := z*T i
  have hU : Function.Injective U := fun _ _ H => hT (mul_left_cancel H)
  rw [classicalF0_coordinate_independence M hM hN hC T U hT hU u v,
    classicalF0_eq_ordered, classicalF0_eq_ordered]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  · simp only [orderedHilbert_torus,U,Units.val_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    field_simp
  · unfold exteriorWeight
    apply Finset.prod_congr rfl
    intro k _
    simp only [U, Units.val_mul]
    split
    · congr 1
      field_simp
    · ring

noncomputable def evalBi (u v : ℝ) : BiPoly →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom u) v

noncomputable def realBi (x : ℝ) : BiPoly := C (C x)

noncomputable def f0Bi {n : ℕ} (T : Fin (n+2) → ℝˣ)
    (M : Matroid (Fin (n+2))) : BiPoly :=
  ∑ s : FinOrder (n+2), realBi (orderedHilbert (torusScalar T) s) *
    ∏ k, if orderBasisFlag M s k then 1+uu*realBi ((T (s k):ℝ)⁻¹)
      else 1+vv*realBi (T (s k):ℝ)

@[simp] theorem evalBi_realBi (u v x : ℝ) : evalBi u v (realBi x) = x := by simp [evalBi,realBi]
@[simp] theorem evalBi_uu (u v : ℝ) : evalBi u v uu = u := by simp [evalBi,uu]
@[simp] theorem evalBi_vv (u v : ℝ) : evalBi u v vv = v := by simp [evalBi,vv]

theorem f0Bi_eval {n : ℕ} (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ) (u v : ℝ) :
    evalBi u v (f0Bi T M) = classicalF0 T hT M hM u v := by
  rw [classicalF0_eq_ordered]
  simp only [f0Bi,map_sum,map_mul,evalBi_realBi,map_prod,exteriorWeight_order]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  cases orderBasisFlag M s k <;> simp [div_eq_mul_inv]

#print axioms classicalF0_scaling
#print axioms f0Bi_eval

theorem evalBi_ext {p q : BiPoly} (H : ∀ u v, evalBi u v p = evalBi u v q) : p=q := by
  apply Polynomial.ext
  intro i
  apply Polynomial.funext
  intro u
  have E : p.map (Polynomial.evalRingHom u) = q.map (Polynomial.evalRingHom u) := by
    apply Polynomial.funext
    intro v
    simpa [evalBi, eval₂_map, eval] using H u v
  simpa only [coeff_map, coe_evalRingHom] using congrArg (fun F : ℝ[X] => F.coeff i) E

noncomputable def scaleBi (p : BiPoly) (a b : ℝ) : BiPoly :=
  (p.map (compRingHom (C a*X))).comp (C (C b)*X)

theorem scaleBi_eval (p : BiPoly) (u v a b : ℝ) :
    evalBi u v (scaleBi p a b) = evalBi (a*u) (b*v) p := by
  change eval₂ (evalRingHom u) v (scaleBi p a b) = eval₂ (evalRingHom (a*u)) (b*v) p
  rw [scaleBi,eval₂_comp,eval₂_map]
  have E : (evalRingHom u).comp (compRingHom (C a*X)) = evalRingHom (a*u) := by
    ext x
    · simp [compRingHom]
    · simp [compRingHom]
  rw [E]
  simp

theorem scaleBi_coeff (p : BiPoly) (a b : ℝ) (i j : ℕ) :
    coeff2 (scaleBi p a b) i j = coeff2 p i j * a^j * b^i := by
  simp only [coeff2,scaleBi,comp_C_mul_X_coeff,coeff_map,←map_pow]
  rw [mul_comm _ (C (b^i)), coeff_C_mul]
  change b^i * ((p.coeff i).comp (C a * X)).coeff j = _
  rw [comp_C_mul_X_coeff]
  ring

theorem f0Bi_diagonal {n : ℕ} (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ) (hN : ∀ i, M.IsNonloop i)
    (hC : ∀ i, ¬M.IsColoop i) : Diagonal (f0Bi T M) := by
  have E : f0Bi T M = scaleBi (f0Bi T M) (2:ℝ)⁻¹ 2 := by
    apply evalBi_ext
    intro u v
    rw [scaleBi_eval, f0Bi_eval T hT M hM, f0Bi_eval T hT M hM]
    simpa [div_eq_mul_inv,mul_comm] using
      classicalF0_scaling T hT M hM hN hC (Units.mk0 2 (by norm_num)) u v
  intro i j hij
  have L := congrArg (fun p => coeff2 p i j) E
  rw [scaleBi_coeff] at L
  by_contra nz
  have F : (2:ℝ)^i = 2^j := by
    have H := congrArg (fun z : ℝ => z * 2^j) L
    rw [inv_pow] at H
    field_simp [show (2:ℝ)^j ≠ 0 by positivity] at H
    apply mul_left_cancel₀ nz
    exact H.symm
  exact hij ((pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective F)

#print axioms f0Bi_diagonal
end KiwiLean.Speyer.Structure

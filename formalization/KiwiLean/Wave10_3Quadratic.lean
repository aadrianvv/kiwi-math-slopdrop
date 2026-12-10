import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import KiwiLean.Wave10_3SquareZero

/-! Quadratic zero counting for the low-rank branch of Wave 10.3. -/
namespace KiwiLean.Wave10_3Quadratic
open Finset MvPolynomial

variable {F : Type*} [Field F] {r : ℕ}

/-- A quadratic function displayed in coordinates, allowing unsymmetrised
coefficients so it is directly applicable to a bilinear expansion. -/
noncomputable def quadPolynomial (c : Fin r → Fin r → F) : MvPolynomial (Fin r) F :=
  ∑ i, ∑ j, C (c i j) * X i * X j

theorem quadPolynomial_eval (c : Fin r → Fin r → F) (x : Fin r → F) :
    eval x (quadPolynomial c) = ∑ i, ∑ j, c i j * x i * x j := by
  simp [quadPolynomial]

theorem quadPolynomial_degree (c : Fin r → Fin r → F) :
    (quadPolynomial c).totalDegree ≤ 2 := by
  unfold quadPolynomial
  refine totalDegree_finsetSum_le (fun i _ => totalDegree_finsetSum_le (fun j _ => ?_))
  calc
    _ ≤ (C (c i j) * X i : MvPolynomial (Fin r) F).totalDegree + (X j : MvPolynomial (Fin r) F).totalDegree :=
      totalDegree_mul _ _
    _ ≤ ((C (c i j) : MvPolynomial (Fin r) F).totalDegree + (X i : MvPolynomial (Fin r) F).totalDegree) +
          (X j : MvPolynomial (Fin r) F).totalDegree :=
      Nat.add_le_add_right (totalDegree_mul _ _) _
    _ = 2 := by simp

/-- Cross-multiplied uniform zero-count bound, valid also in dimension zero. -/
theorem degree_two_zero_count (p : ℕ) [Fact p.Prime] [NeZero p]
    (q : MvPolynomial (Fin r) (ZMod p)) (hq : q ≠ 0) (hd : q.totalDegree ≤ 2) :
    (univ.filter (fun x : Fin r → ZMod p => eval x q = 0)).card * p ≤ 2 * p ^ r := by
  classical
  have H := schwartz_zippel_totalDegree hq (univ : Finset (ZMod p))
  simp only [Fintype.piFinset_univ, card_univ, ZMod.card] at H
  have hp : (0 : ℚ≥0) < (p : ℚ≥0) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have H₂ := H.trans (div_le_div_of_nonneg_right (show (q.totalDegree : ℚ≥0) ≤ 2 by
    exact_mod_cast hd) hp.le)
  have he := (div_le_iff₀ (pow_pos hp r)).mp H₂
  rw [div_mul_eq_mul_div] at he
  exact_mod_cast (le_div_iff₀ hp).mp he

/-- The nonzero witness is at the level of evaluations, as in the actual
square-zero algebra argument; no coefficient-level test is required. -/
theorem quadratic_zero_count (p : ℕ) [Fact p.Prime] [NeZero p]
    (c : Fin r → Fin r → ZMod p)
    (hc : ∃ x : Fin r → ZMod p, ∑ i, ∑ j, c i j * x i * x j ≠ 0) :
    (univ.filter (fun x : Fin r → ZMod p => ∑ i, ∑ j, c i j * x i * x j = 0)).card * p ≤
      2 * p ^ r := by
  classical
  obtain ⟨x,hx⟩ := hc
  have hq : quadPolynomial c ≠ 0 := by
    intro h
    exact hx (by rw [← quadPolynomial_eval, h, map_zero])
  simpa only [quadPolynomial_eval] using degree_two_zero_count p (quadPolynomial c) hq
    (quadPolynomial_degree c)

/-- A bilinear map in coordinates can be read by Schwartz–Zippel without
manually expanding the quadratic polynomial. -/
theorem bilinear_diagonal_zero_count (p : ℕ) [Fact p.Prime] [NeZero p]
    (B : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hB : ∃ x, B x x ≠ 0) :
    (univ.filter (fun x => B x x = 0)).card * p ≤ 2 * p ^ r := by
  let e (i : Fin r) : Fin r → ZMod p := Pi.single i 1
  let c (i j : Fin r) := B (e i) (e j)
  have hc' (x : Fin r → ZMod p) : B x x = ∑ i, ∑ j, c i j * x i * x j := by
    have H : ∑ i, x i • e i = x := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, e, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
    calc
      _ = B (∑ i, x i • e i) (∑ j, x j • e j) := by rw [H]
      _ = _ := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, c]
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
  exact quadratic_zero_count p c (by simpa only [← hc'] using hB) |> fun h => by
    simpa only [← hc'] using h

section SquareZero
open KiwiLean.Wave10_3SquareZero
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multiplication by one variable, linear in the coefficient array. -/
def mulVarMap (i : V) : Coeff V F →ₗ[F] Coeff V F where
  toFun g := mulVar g i
  map_add' x y := by
    ext S
    by_cases h : i ∈ S <;> simp [mulVar,h]
  map_smul' c x := by
    ext S
    by_cases h : i ∈ S <;> simp [mulVar,h]

/-- Multiplication by the given form, linear in the coefficient array. -/
def mulFormMapLeft (u : V → F) : Coeff V F →ₗ[F] Coeff V F :=
  ∑ i, u i • mulVarMap i

theorem mulFormMapLeft_apply (u : V → F) (g : Coeff V F) :
    mulFormMapLeft u g = mulForm g u := by
  simp [mulFormMapLeft, LinearMap.sum_apply, mulVarMap, mulForm]

/-- Multiplication by the form, linear in its coefficients. -/
def mulFormMapRight (g : Coeff V F) : (V → F) →ₗ[F] Coeff V F where
  toFun u := mulForm g u
  map_add' u v := by
    simp [mulForm, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c u := by
    simp [mulForm, Pi.smul_apply, smul_smul, smul_sum, smul_eq_mul]

theorem mulFormMapRight_apply (g : Coeff V F) (u : V → F) :
    mulFormMapRight g u = mulForm g u := rfl

theorem mulForms_comm (g : Coeff V F) (u v : V → F) :
    mulForm (mulForm g v) u = mulForm (mulForm g u) v := by
  calc
    _ = mulFormMapLeft u (mulForm g v) := (mulFormMapLeft_apply u _).symm
    _ = mulFormMapLeft v (mulForm g u) := by
      unfold mulForm
      simp only [map_sum, map_smul, mulFormMapLeft_apply]
      simp_rw [mulForm, smul_sum, smul_smul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [mul_comm (v j) (u i), mulVar_comm]
    _ = _ := mulFormMapLeft_apply v _

/-- The diagonal quadratic form is constant on fibers of (u mapsto uG). -/
theorem square_factors_through_image (g : Coeff V F) {u v : V → F}
    (h : mulForm g u = mulForm g v) :
    mulForm (mulForm g u) u = mulForm (mulForm g v) v := by
  calc
    _ = mulForm (mulForm g v) u := by rw [h]
    _ = mulForm (mulForm g u) v := mulForms_comm g u v
    _ = _ := by rw [h]

/-- Coefficient at T after multiplication by two forms. -/
def squareCoeffBilin (g : Coeff V F) (T : Finset V) :
    (V → F) →ₗ[F] (V → F) →ₗ[F] F := by
  refine LinearMap.mk₂ F (fun u v => mulForm (mulForm g v) u T) ?_ ?_ ?_ ?_
  · intro u v w
    exact congrFun (map_add (mulFormMapRight (mulForm g w)) u v) T
  · intro c u w
    exact congrFun (map_smul (mulFormMapRight (mulForm g w)) c u) T
  · intro u v w
    have H := congrFun (map_add ((mulFormMapLeft u).comp (mulFormMapRight g)) v w) T
    simpa only [LinearMap.comp_apply, mulFormMapLeft_apply, mulFormMapRight_apply, Pi.add_apply, Pi.smul_apply] using H
  · intro c u v
    have H := congrFun (map_smul ((mulFormMapLeft u).comp (mulFormMapRight g)) c v) T
    simpa only [LinearMap.comp_apply, mulFormMapLeft_apply, mulFormMapRight_apply, Pi.add_apply, Pi.smul_apply] using H

theorem squareCoeffBilin_apply (g : Coeff V F) (T : Finset V) (u v : V → F) :
    squareCoeffBilin g T u v = mulForm (mulForm g v) u T := rfl

/-- Count zeros for a square-zero quadratic functional in coordinates of
any linear chart into the original form coefficients. -/
theorem squareCoeff_chart_zero_count (p : ℕ) [Fact p.Prime] [NeZero p]
    (g : Coeff V (ZMod p)) (T : Finset V)
    (L : (Fin r → ZMod p) →ₗ[ZMod p] (V → ZMod p))
    (h : ∃ x, mulForm (mulForm g (L x)) (L x) T ≠ 0) :
    (univ.filter (fun x => mulForm (mulForm g (L x)) (L x) T = 0)).card * p ≤ 2 * p ^ r := by
  let b := ((squareCoeffBilin g T).compl₂ L).comp L
  exact bilinear_diagonal_zero_count p b h

theorem mulForm_single (g : Coeff V F) (i : V) :
    mulForm g (Pi.single i (1 : F)) = mulVar g i := by
  classical
  unfold mulForm
  have H (j : V) :
      (Pi.single i (1 : F) : V → F) j • mulVar g j = if j=i then mulVar g j else 0 := by
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  simp [H]

/-- The diagonal vanishes on each generating direction (x_iG). -/
theorem squareCoeff_single_zero (g : Coeff V F) (T : Finset V) (i : V) :
    squareCoeffBilin g T (Pi.single i 1) (Pi.single i 1) = 0 := by
  rw [squareCoeffBilin_apply, mulForm_single, mulForm_single, mulVar_sq_zero]
  rfl

/-- Two fresh indices give the precise nonzero witness for the quadratic. -/
theorem squareCoeff_two_fresh (g : Coeff V F) (S : Finset V) {i j : V}
    (hne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    let u : V → F := Pi.single i 1 + Pi.single j 1
    squareCoeffBilin g (insert i (insert j S)) u u = 2 * g S := by
  dsimp only
  simp only [map_add, LinearMap.add_apply, squareCoeffBilin_apply, mulForm_single]
  rw [mulVar_sq_zero, mulVar_sq_zero, mulVar_comm g i j, two_fresh_coeff g S hne hi hj]
  change ((0 : F) + g S) + (g S + 0) = 2 * g S
  ring

/-- A chart that represents the image of the sum of the two fresh directions
inherits the nonzero point, independently of the chosen representative. -/
theorem squareCoeff_chart_nonzero_of_fresh_pair (g : Coeff V F) (S : Finset V)
    (hS : g S ≠ 0) (h2 : (2 : F) ≠ 0) {i j : V}
    (hne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (L : (Fin r → F) →ₗ[F] (V → F))
    (hL : ∃ x, mulForm g (L x) = mulForm g (Pi.single i 1 + Pi.single j 1)) :
    ∃ x, mulForm (mulForm g (L x)) (L x) (insert i (insert j S)) ≠ 0 := by
  obtain ⟨x,hx⟩ := hL
  refine ⟨x,?_⟩
  rw [square_factors_through_image g hx, ← squareCoeffBilin_apply,
    squareCoeff_two_fresh g S hne hi hj]
  exact mul_ne_zero h2 hS

/-- If a mass at least u is distributed over at most αM atoms and the
total collision mass is bounded by D, the reciprocal M⁻¹ is small. -/
theorem inverse_size_le_collision {I : Type*} (s : Finset I) (w : I → ℝ)
    (u D M α : ℝ) (hu : 0 < u) (hM : 0 < M) (hD : 0 ≤ D)
    (hmass : u ≤ ∑ a ∈ s, w a) (henergy : ∑ a ∈ s, (w a)^2 ≤ D)
    (hsize : (s.card : ℝ) ≤ α * M) :
    M⁻¹ ≤ (α / u^2) * D := by
  have E : u^2 ≤ (α * D) * M := calc
    _ ≤ (∑ a ∈ s, w a)^2 := pow_le_pow_left₀ hu.le hmass _
    _ ≤ (s.card : ℝ) * ∑ a ∈ s, (w a)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ) * D := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _)
    _ ≤ (α * M) * D := mul_le_mul_of_nonneg_right hsize hD
    _ = _ := by ring
  have U : (u^2) * M⁻¹ ≤ α * D := by
    simpa only [div_eq_mul_inv] using (div_le_iff₀ hM).mpr E
  have U' : M⁻¹ * u^2 ≤ α * D := by simpa only [mul_comm (u^2) M⁻¹] using U
  simpa only [div_eq_mul_inv, mul_right_comm] using (le_div_iff₀ (pow_pos hu 2)).mpr U'

/-- The nonzero-quadratic branch of the collision bound, once the empirical
frequent support is expressed in basis coordinates. -/
theorem squareCoeff_chart_collision {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℕ) [Fact p.Prime] [NeZero p] (g : Coeff V (ZMod p)) (T : Finset V)
    (L : (Fin r → ZMod p) →ₗ[ZMod p] (V → ZMod p))
    (h : ∃ x, mulForm (mulForm g (L x)) (L x) T ≠ 0)
    (s : Finset (Fin r → ZMod p))
    (hs : ∀ x ∈ s, mulForm (mulForm g (L x)) (L x) T = 0)
    (w : (Fin r → ZMod p) → ℝ) (u D : ℝ) (hu : 0 < u) (hD : 0 ≤ D)
    (hmass : u ≤ ∑ x ∈ s, w x) (henergy : ∑ x ∈ s, (w x)^2 ≤ D) :
    ((p:ℝ)^r)⁻¹ ≤ ((2 / (p:ℝ)) / u^2) * D := by
  classical
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine inverse_size_le_collision s w u D _ _ hu (pow_pos hp r) hD hmass henergy ?_
  have N := squareCoeff_chart_zero_count p g T L h
  have K : s.card ≤ (univ.filter (fun x => mulForm (mulForm g (L x)) (L x) T = 0)).card :=
    card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,hs x hx⟩)
  have KP : s.card * p ≤ 2*p^r := (Nat.mul_le_mul_right p K).trans N
  have Z : (s.card : ℝ) * (p:ℝ) ≤ 2 * (p:ℝ)^r := by exact_mod_cast KP
  have Z' := (le_div_iff₀ hp).mpr Z
  simpa only [div_mul_eq_mul_div] using Z'

/-- If a square-free coefficient is nonzero, the images of the unused
variables are linearly independent. -/
theorem unused_mulVar_independent (g : Coeff V F) (S : Finset V) (hS : g S ≠ 0) :
    LinearIndependent F (fun i : {i : V // i ∉ S} => mulVar g i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let u (j : V) := if hj : j ∉ S then a ⟨j,hj⟩ else 0
  have H (T : Finset V) : ∑ j ∈ univ \ S, u j * mulVar g j T = 0 := by
    rw [sum_subtype (p := fun j => j ∉ S) _ (by simp)]
    have HE := congrFun ha T
    rw [sum_apply] at HE
    calc
      _ = ∑ j : {i : V // i ∉ S}, a j * mulVar g j.1 T := by
        apply sum_congr rfl
        intro j _
        simp only [u,dite_eq_left j.property]
      _ = 0 := by simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using HE
  simpa [u,i.property] using pivot_coefficients g S hS u H i.1 i.property

/-- Dimension bound on the actual range of multiplication by the witness. -/
theorem mulForm_range_finrank_lower (g : Coeff V F) (S : Finset V) (hS : g S ≠ 0) :
    Fintype.card V - S.card ≤ Module.finrank F (LinearMap.range (mulFormMapRight g)) := by
  classical
  have HE (i : {i : V // i ∉ S}) : mulVar g i.1 ∈ LinearMap.range (mulFormMapRight g) :=
    LinearMap.mem_range.mpr ⟨Pi.single i.1 1, mulForm_single g i.1⟩
  have h := (unused_mulVar_independent g S hS).codRestrict _ HE
  let : Module.Finite F (V → F) := Module.Finite.pi (M := fun _ : V => F)
  let : Module.Finite F (LinearMap.range (mulFormMapRight g)) :=
    Module.Finite.range (mulFormMapRight g)
  have H := h.fintype_card_le_finrank
  rw [Fintype.card_subtype_compl, Fintype.card_subtype (fun i : V => i ∈ S)] at H
  simpa using H

#print axioms unused_mulVar_independent
#print axioms mulForm_range_finrank_lower
#print axioms squareCoeff_chart_collision
#print axioms squareCoeff_single_zero
#print axioms squareCoeff_two_fresh
#print axioms squareCoeff_chart_nonzero_of_fresh_pair
#print axioms square_factors_through_image
#print axioms squareCoeff_chart_zero_count
end SquareZero
#print axioms degree_two_zero_count
#print axioms quadratic_zero_count
end KiwiLean.Wave10_3Quadratic

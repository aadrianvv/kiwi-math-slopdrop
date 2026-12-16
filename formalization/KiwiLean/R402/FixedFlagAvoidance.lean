module

public import KiwiLean.R402.FixedSurfaceGenericRanks
public import KiwiLean.R402.GrassmannianSquareZero

@[expose] public section

/-!
# R402 §5: an actual two-stage flag avoids a genuine chart guard

Write a plane as w₁ = a₀u₀ + a₁u₁ + a₂w₀ and a line inside it as
w₀ = z₀u₀ + z₁u₁. The resulting graph has first row z and second
row a|₂ + a₂ z. Every graph line occurs. A witness in the original
principal open lets us keep its first row fixed while selecting a
plane; this gives a nonzero polynomial guard on the plane choices.
After choosing the plane, the corresponding line guard is nonzero
at that retained row. No generic flag is assumed.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedFlagAvoidance

open MvPolynomial GrassmannianSquareZero PolynomialOpenSpan
open FixedSurfaceGenericRanks
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

abbrev PlaneParameters (K : Type*) := Fin 3 → K
abbrev LineParameters (K : Type*) := Fin 2 → K

def planeLeft (i : Fin 2) : Fin 3 := Fin.castLE (by decide) i

def flagPoint (a : PlaneParameters K) (z : LineParameters K) : Chart → K :=
  fun ji => (![z ji.2, a (planeLeft ji.2) + a 2 * z ji.2] : Fin 2 → K) ji.1

/-- Every graph line has a containing plane in this affine gauge. -/
theorem flagPoint_surjective (x : Chart → K) :
    ∃ (a : PlaneParameters K) (z : LineParameters K), flagPoint a z = x := by
  refine ⟨![x (1, 0), x (1, 1), 0], fun i => x (0, i), ?_⟩
  funext ji
  obtain ⟨j, i⟩ := ji
  fin_cases j <;> fin_cases i <;> simp [flagPoint, planeLeft]

def planePointPolynomial (z : LineParameters K) : Chart → MvPolynomial (Fin 3) K :=
  fun ji => (![MvPolynomial.C (z ji.2),
    MvPolynomial.X (planeLeft ji.2) + MvPolynomial.X 2 * MvPolynomial.C (z ji.2)] :
    Fin 2 → MvPolynomial (Fin 3) K) ji.1

def linePointPolynomial (a : PlaneParameters K) : Chart → MvPolynomial (Fin 2) K :=
  fun ji => (![MvPolynomial.X ji.2,
    MvPolynomial.C (a (planeLeft ji.2)) + MvPolynomial.C (a 2) * MvPolynomial.X ji.2] :
    Fin 2 → MvPolynomial (Fin 2) K) ji.1

/-- The initial guard after anchoring one actual row from an existing line. -/
def planeGuard (q : MvPolynomial Chart K) (z : LineParameters K) : MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval (planePointPolynomial z) q

/-- The guard for lines in the chosen actual affine plane. -/
def lineGuard (q : MvPolynomial Chart K) (a : PlaneParameters K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (linePointPolynomial a) q

theorem eval_planeGuard (q : MvPolynomial Chart K) (a : PlaneParameters K) (z : LineParameters K) :
    MvPolynomial.eval a (planeGuard q z) = MvPolynomial.eval (flagPoint a z) q := by
  have comp : (MvPolynomial.aeval a).comp (MvPolynomial.aeval (planePointPolynomial z)) =
      MvPolynomial.aeval (flagPoint a z) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, i⟩
    fin_cases j <;> simp [planePointPolynomial, flagPoint]
  simpa only [AlgHom.comp_apply, aeval_eq_eval, planeGuard] using DFunLike.congr_fun comp q

theorem eval_lineGuard (q : MvPolynomial Chart K) (a : PlaneParameters K) (z : LineParameters K) :
    MvPolynomial.eval z (lineGuard q a) = MvPolynomial.eval (flagPoint a z) q := by
  have comp : (MvPolynomial.aeval z).comp (MvPolynomial.aeval (linePointPolynomial a)) =
      MvPolynomial.aeval (flagPoint a z) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, i⟩
    fin_cases j <;> simp [linePointPolynomial, flagPoint]
  simpa only [AlgHom.comp_apply, aeval_eq_eval, lineGuard] using DFunLike.congr_fun comp q

/-- Affine-line restriction of a polynomial guard. -/
def guardOnLine {σ : Type*} (q : MvPolynomial σ K) (x y : σ → K) : K[X] :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) q

theorem eval_guardOnLine {σ : Type*} (q : MvPolynomial σ K) (x y : σ → K) (s : K) :
    (guardOnLine q x y).eval s = MvPolynomial.eval (x + s • y) q := by
  have comp : (Polynomial.aeval s).comp
      (MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)) =
        MvPolynomial.aeval (x + s • y) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (y i) s]
  simpa only [AlgHom.comp_apply, aeval_eq_eval, guardOnLine, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id] using DFunLike.congr_fun comp q

/-- A genuine principal open in an affine parameter space satisfies
the exact finite rank-choice guard interface. -/
theorem polynomial_guard_certified {σ : Type*} (q : MvPolynomial σ K) :
    CertifiedOnLines (K := K) {x : σ → K | MvPolynomial.eval x q ≠ 0} := by
  intro x y s₀ h
  refine ⟨guardOnLine q x y, ?_, fun s hs => ?_⟩
  · intro zero
    exact h (by rw [← eval_guardOnLine, zero, Polynomial.eval_zero])
  · change MvPolynomial.eval (x + s • y) q ≠ 0
    rwa [← eval_guardOnLine]

theorem polynomial_guard_nonempty [Infinite K] {σ : Type*} (q : MvPolynomial σ K) (q_ne : q ≠ 0) :
    ({x : σ → K | MvPolynomial.eval x q ≠ 0} : Set (σ → K)).Nonempty := by
  change ∃ x : σ → K, MvPolynomial.eval x q ≠ 0
  by_contra! none
  apply q_ne
  apply zero_of_vanish_on_principal_open q 1 one_ne_zero
  exact fun x _ => none x

/-- Every plane on the first explicit open has an actual line witness
on the original open, so its line guard is not the zero polynomial. -/
theorem exists_plane_anchor [Infinite K] (q : MvPolynomial Chart K) (q_ne : q ≠ 0) :
    ∃ z : LineParameters K, planeGuard q z ≠ 0 ∧
      ∀ a : PlaneParameters K, MvPolynomial.eval a (planeGuard q z) ≠ 0 →
        MvPolynomial.eval z (lineGuard q a) ≠ 0 ∧ lineGuard q a ≠ 0 := by
  obtain ⟨x, x_ne⟩ := polynomial_guard_nonempty q q_ne
  obtain ⟨a, z, represented⟩ := flagPoint_surjective x
  have atPoint : MvPolynomial.eval a (planeGuard q z) ≠ 0 := by
    rwa [eval_planeGuard, represented]
  refine ⟨z, fun zero => atPoint (by rw [zero, map_zero]), fun a ha => ?_⟩
  have hz : MvPolynomial.eval z (lineGuard q a) ≠ 0 := by rwa [eval_lineGuard, ← eval_planeGuard]
  exact ⟨hz, fun zero => hz (by rw [zero, map_zero])⟩

/-- Select a genuine flag in the original graph open while meeting
finitely many witnessed polynomial-line conditions at each step.
The second conditions may depend on the plane genuinely chosen. -/
theorem choose_flag_with_conditions [Infinite K] {ι₁ ι₂ : Type*}
    (q : MvPolynomial Chart K) (q_ne : q ≠ 0)
    (planes : Finset ι₁) (planeSets : ι₁ → Set (PlaneParameters K))
    (planeGood : ∀ i ∈ planes, CertifiedOnLines (K := K) (planeSets i))
    (planeExists : ∀ i ∈ planes, (planeSets i).Nonempty)
    (lines : Finset ι₂) (lineSets : PlaneParameters K → ι₂ → Set (LineParameters K))
    (lineGood : ∀ a, ∀ i ∈ lines, CertifiedOnLines (K := K) (lineSets a i))
    (lineExists : ∀ a, ∀ i ∈ lines, (lineSets a i).Nonempty) :
    ∃ (a : PlaneParameters K) (z : LineParameters K), MvPolynomial.eval (flagPoint a z) q ≠ 0 ∧
      (∀ i ∈ planes, a ∈ planeSets i) ∧ (∀ i ∈ lines, z ∈ lineSets a i) := by
  obtain ⟨anchor, guard_ne, second_guard⟩ := exists_plane_anchor q q_ne
  obtain ⟨a, ha, planeAll⟩ := exists_in_finite_conditions planes planeSets planeGood planeExists
    _ (polynomial_guard_certified (planeGuard q anchor)) (polynomial_guard_nonempty _ guard_ne)
  obtain ⟨_, line_ne⟩ := second_guard a ha
  obtain ⟨z, hz, lineAll⟩ := exists_in_finite_conditions lines (lineSets a)
    (lineGood a) (lineExists a) _ (polynomial_guard_certified (lineGuard q a))
    (polynomial_guard_nonempty _ line_ne)
  have final : MvPolynomial.eval z (lineGuard q a) ≠ 0 := hz
  exact ⟨a, z, (by rwa [← eval_lineGuard]), planeAll, lineAll⟩

end

end KiwiLean.R402.FixedFlagAvoidance

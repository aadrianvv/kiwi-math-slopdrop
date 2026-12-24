import KiwiLean.R402.ApolarChartFamily
import KiwiLean.R402.SquareZeroHilbertBudget
import KiwiLean.R402.NormalizedHilbert

/-!
# The strict half-rank bound for the square-zero span

R402 §1, equation (2). The actual annihilator quotient has
h_k=dim E and h_s+dim E≤dim S_s. Uniform deletion supplies
h_k/dim S_k≤h_s/dim S_s. Since k>s, the ambient degree dimension
strictly increases in four variables; the resulting bound is strict.
-/

namespace KiwiLean.R402.SquareZeroRankBound

open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient R401.MacaulayTransport
open ApolarChartFamily ApolarPolar GrassmannianSquareZero PolynomialOpenSpan SquareZeroSpan
open SquareZeroHilbertBudget NormalizedHilbert

variable {K : Type*} [Field K]

/-- Scalar part of (2), in natural-number form. -/
theorem strict_half_from_normalized_budget {x y small large : ℕ}
    (positive : 0 < x) (ambientIncrease : small < large)
    (budget : x+y ≤ small) (normalized : x*small ≤ y*large) : 2*x < large := by
  have total : x*large+x*small ≤ small*large := calc
    x*large+x*small ≤ x*large+y*large := Nat.add_le_add_left normalized _
    _ = (x+y)*large := by rw [Nat.add_mul]
    _ ≤ small*large := Nat.mul_le_mul_right _ budget
  by_contra! opposite
  have compressed := total.trans (Nat.mul_le_mul_left small opposite)
  have enlarged : small*(2*x) < x*large+x*small := calc
    small*(2*x) = x*small + x*small := by ring
    _ < x*large+x*small :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ambientIncrease positive) _
  exact (not_lt_of_ge compressed) enlarged

private theorem ambient_strict {s k : ℕ} (order : s < k) :
    (s+3).choose 3 < (k+3).choose 3 := by
  calc
    (s+3).choose 3 < (s+3+1).choose 3 := by
      rw [show (s+3+1).choose 3 = (s+3).choose 2 + (s+3).choose 3 from Nat.choose_succ_succ _ _]
      have positive : 0 < (s+3).choose 2 := Nat.choose_pos (by omega)
      omega
    _ ≤ (k+3).choose 3 := Nat.choose_le_choose 3 (by omega)

private noncomputable def fourVariables : Vars ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by simp [Vars])

/-- The paper's strict bound (2\dim E<\binom{k+3}{3}), (k=d-s),
for the actual square-zero subspace in the apolar algebra. -/
theorem squareZero_rank_lt_half_choose {d s : ℕ} (top : H Vars K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) (nonzero : E ≠ ⊥) (graded : E ≤ grade top s)
    (squareZero : E*E=⊥) (order : s<d-s) :
    2*finrank K E < (d-s+3).choose 3 := by
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  let J := spanAnnihilator top E
  let Jnum := renameIdeal fourVariables J
  have inside : s ≤ d := by omega
  have exactComplement : finrank K (quotientPiece J (d-s)) = finrank K E :=
    complementary_hilbert_eq top E inside graded
  have dimS : finrank K (H Vars K s) = (s+3).choose 3 := by
    rw [(renameGrade (K:=K) fourVariables s).finrank_eq]
    exact homogeneous_finrank 3 K s
  have inequalities := squareZero_hilbert_budget top E graded squareZero
  have budget := inequalities.1.trans (inequalities.2.trans_eq dimS)
  change finrank K E + finrank K (quotientPiece J s) ≤ _ at budget
  have normalized := normalized_hilbert_cross (n:=3) Jnum order.le
  change finrank K (quotientPiece (renameIdeal fourVariables J) (d-s)) * (s+3).choose 3 ≤
    finrank K (quotientPiece (renameIdeal fourVariables J) s) * (d-s+3).choose 3 at normalized
  rw [quotientPiece_finrank_rename fourVariables J (d-s),
    quotientPiece_finrank_rename fourVariables J s,exactComplement] at normalized
  have Epos : 0 < finrank K E := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr nonzero)
  exact strict_half_from_normalized_budget Epos (ambient_strict order) budget normalized

/-- The complete §1 bound on the chart-selected span, before binary
apolar structure, transverse jets, or support analysis. The minimality
input remains exact: a first-half dip in the smaller polar is excluded. -/
theorem dip_gives_bounded_squareZero_chart_family [Infinite K] {d i : ℕ}
    (hi : 0 < i) (half : 2*i≤d)
    (top : H Vars K d →ₗ[K] K) (topNonzero : top ≠ 0)
    (dip : finrank K (quotientPiece (apolarIdeal top) i) <
      finrank K (quotientPiece (apolarIdeal top) (i-1)))
    (smaller_socle : 2*i<d → ∀ L : H Vars K 1,
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) (i-1)) ≤
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) i))
    {ι : Type*} [Fintype ι] (e : Basis ι K (AlgebraOf top)) :
    ∃ (q : MvPolynomial Chart K) (P : ι → MvPolynomial Chart K), q ≠ 0 ∧
      (∀ x, MvPolynomial.eval x q ≠ 0 →
        evaluatedVector e P x ≠ 0 ∧ evaluatedVector e P x ∈ grade top (i-1) ∧
          ∀ j, chartForms top (annihilatorForm x j) ∈
            linearKillers (gradedSource top topNonzero) (evaluatedVector e P x)) ∧
      let E := Submodule.span K ((evaluatedVector e P) '' {x | MvPolynomial.eval x q ≠ 0})
      E ≠ ⊥ ∧ E ≤ grade top (i-1) ∧ E*E=⊥ ∧ 2*finrank K E < (d-i+4).choose 3 := by
  obtain ⟨q,P,qNe,selected,nonzero,graded,squareZero⟩ :=
    dip_gives_chart_squareZero_family hi half top topNonzero dip smaller_socle e
  refine ⟨q,P,qNe,selected,nonzero,graded,squareZero,?_⟩
  have order : i-1 < d-(i-1) := by omega
  have bound := squareZero_rank_lt_half_choose top _ nonzero graded squareZero order
  rwa [show d-(i-1)+3 = d-i+4 by omega] at bound

end KiwiLean.R402.SquareZeroRankBound

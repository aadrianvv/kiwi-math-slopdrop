import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-! Amdeberhan, MathOverflow 430710. Gaussian binomials are defined by the
source's q-factorial quotient. All divisions below are by monic polynomials
over the integers, with exactness checked by multiplication. -/

noncomputable section

namespace KiwiLean.Wave44_3
open Polynomial

private abbrev P := Polynomial ℤ

def qInteger (n : ℕ) : P := ∑ j ∈ Finset.range n, X ^ j

def qFactorial : ℕ → P
  | 0 => 1
  | n+1 => qFactorial n * qInteger (n+1)

def gaussian (n k : ℕ) : P := qFactorial n /ₘ (qFactorial k * qFactorial (n-k))

private theorem factorialMonic (n : ℕ) : (qFactorial n).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih => exact ih.mul (monic_geom_sum_X (Nat.succ_ne_zero n))

private def G : P := 1 + X + 2*X^2 + X^3 + X^4
private def g : P := 1 + X + X^2 + X^3 + X^4
private def H : P := 1 - X + X^3 + X^8 + X^12 + X^17 - X^19 + X^20

private theorem gauss_eq {n k : ℕ} {p : P}
    (h : qFactorial n = (qFactorial k * qFactorial (n-k)) * p) :
    gaussian n k = p := by
  unfold gaussian
  rw [h, mul_divByMonic_cancel_left _ ((factorialMonic k).mul (factorialMonic (n-k)))]

private theorem large : gaussian 16 2 = G*g*H := by
  apply gauss_eq
  change qFactorial 14 * qInteger 15 * qInteger 16 = (qFactorial 2 * qFactorial 14) * _
  have h : qInteger 15 * qInteger 16 = qFactorial 2 * (G*g*H) := by
    norm_num [qFactorial, qInteger, Finset.sum_range_succ, G, g, H]; ring
  rw [mul_assoc,h]
  ring

private theorem small : gaussian 4 2 = G ∧ gaussian 5 1 = g := by
  constructor <;> apply gauss_eq <;>
    norm_num [qFactorial,qInteger,Finset.sum_range_succ,G,g]; ring

/-- Both coefficient comparisons, the product-degree constraint and the two
divisibilities hold. The normalized quotient has coefficient −1 in degree 3. -/
theorem quotient_counterexample :
    let F := gaussian 16 2
    let f := gaussian 16 2
    let B := gaussian 4 2
    let b := gaussian 5 1
    (∀ i, f.coeff i ≤ F.coeff i) ∧ (∀ i, b.coeff i ≤ B.coeff i) ∧
    (F*B).degree = (f*b).degree ∧ b ∣ F ∧ B ∣ f ∧
    B*b ∣ F*B-f*b ∧ ((F*B-f*b) /ₘ (B*b)).coeff 3 = -1 := by
  dsimp only
  rw [large,small.1,small.2]
  have diff : G = g + X^2 := by unfold G g; ring
  have mG : G.Monic := by unfold G; monicity <;> decide
  have mg : g.Monic := by unfold g; monicity <;> decide
  have dG : G.natDegree = 4 := by unfold G; compute_degree!
  have dg : g.natDegree = 4 := by unfold g; compute_degree!
  have identity : G*g*H*G - G*g*H*g = (G*g)*(X^2*H) := by rw [diff]; ring
  refine ⟨fun _ => le_rfl, ?_, ?_, ⟨G*H, by ring⟩, ⟨g*H, by ring⟩, ⟨_,identity⟩, ?_⟩
  · intro i
    rw [diff,coeff_add,coeff_X_pow]
    split <;> omega
  · simp only [degree_mul,degree_eq_natDegree mG.ne_zero,degree_eq_natDegree mg.ne_zero,dG,dg]
  · rw [identity,mul_divByMonic_cancel_left _ (mG.mul mg)]
    change (X^2 * H).coeff (1+2) = -1
    rw [coeff_X_pow_mul]
    norm_num [H,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one]

#print axioms quotient_counterexample

end KiwiLean.Wave44_3

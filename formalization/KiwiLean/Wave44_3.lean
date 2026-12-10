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


private theorem cert60_1 : qInteger 2 * G * g ∣ qInteger 60 * qInteger 1 := by
  refine ⟨1 - 2*X + X^2 + X^3 - X^4 + X^8 - X^9 + X^12 - X^13 + X^15 - X^16 + X^18 - X^19 + X^20 - X^21 + X^23 - X^25 + X^27 - X^29 + X^30 - X^31 + X^32 - X^34 + X^35 - X^37 + X^38 - X^41 + X^42 - X^46 + X^47 + X^48 - 2*X^49 + X^50, ?_⟩
  norm_num [qInteger, Finset.sum_range_succ, G, g]
  ring

private theorem cert12_5 : qInteger 2 * G * g ∣ qInteger 12 * qInteger 5 := by
  refine ⟨1 - X + X^3 - X^5 + X^6, ?_⟩
  norm_num [qInteger, Finset.sum_range_succ, G, g]
  ring

private theorem cert15_4 : qInteger 2 * G * g ∣ qInteger 15 * qInteger 4 := by
  refine ⟨1 - X + X^3 - X^4 + X^5 - X^7 + X^8, ?_⟩
  norm_num [qInteger, Finset.sum_range_succ, G, g]
  ring

private theorem cert3_20 : qInteger 2 * G * g ∣ qInteger 3 * qInteger 20 := by
  refine ⟨1 - X + X^4 - X^6 + X^8 - X^11 + X^12, ?_⟩
  norm_num [qInteger, Finset.sum_range_succ, G, g]
  ring


private lemma qadd (a b : ℕ) : qInteger (a+b) = qInteger a + X^a * qInteger b := by
  simp only [qInteger, Finset.sum_range_add, Finset.mul_sum, pow_add]

private lemma qproduct (d r : ℕ) :
    qInteger (d*r) = qInteger d * (∑ i ∈ Finset.range r, X^(d*i)) := by
  induction r with
  | zero => simp [qInteger]
  | succ r ih =>
    rw [Nat.mul_succ,qadd,ih,Finset.sum_range_succ,mul_add,mul_comm (X^(d*r))]

private lemma qdvd {d a : ℕ} (h : d ∣ a) : qInteger d ∣ qInteger a := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨_,qproduct d r⟩

private lemma extend_cert {d e a b : ℕ} (h : qInteger 2 * G * g ∣ qInteger d * qInteger e)
    (hd : d ∣ a) (he : e ∣ b) :
    qInteger 2 * G * g ∣ qInteger a * qInteger b :=
  h.trans (mul_dvd_mul (qdvd hd) (qdvd he))

private lemma factor_cert (b : ℕ)
    (h3 : b%3=1 ∨ b%3=2) (h4 : b%4=2 ∨ b%4=3) (h5 : b%5=3 ∨ b%5=4) :
    qInteger 2 * G * g ∣ qInteger (b+1) * qInteger (b+2) := by
  have swap {d e : ℕ} (h : qInteger 2 * G * g ∣ qInteger d * qInteger e) :
      qInteger 2 * G * g ∣ qInteger e * qInteger d := by rwa [mul_comm (qInteger e)]
  rcases h3 with h3|h3 <;> rcases h4 with h4|h4 <;> rcases h5 with h5|h5
  · exact extend_cert (swap cert60_1) (by omega) (by omega)
  · exact extend_cert (swap cert12_5) (by omega) (by omega)
  · exact extend_cert (swap cert15_4) (by omega) (by omega)
  · exact extend_cert (swap cert3_20) (by omega) (by omega)
  · exact extend_cert cert3_20 (by omega) (by omega)
  · exact extend_cert cert15_4 (by omega) (by omega)
  · exact extend_cert cert12_5 (by omega) (by omega)
  · exact extend_cert cert60_1 (by omega) (by omega)

private lemma coeff_mul_0 (p q : P) : (p*q).coeff 0 = p.coeff 0*q.coeff 0 := by
  simp [coeff_mul]

private lemma coeff_mul_1 (p q : P) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.antidiagonal_succ]

private lemma qlow {n : ℕ} (hn : 2 ≤ n) : (qInteger n).coeff 0 = 1 ∧ (qInteger n).coeff 1 = 1 := by
  rw [← Nat.add_sub_of_le hn,qadd]
  constructor
  · simp [qInteger,Finset.sum_range_succ]
  · norm_num [qInteger,Finset.sum_range_succ,coeff_mul_1,coeff_X_pow,coeff_one]

/-- Every indicated congruence class gives genuinely divisible Gaussian products
and the same negative cubic coefficient, without external computation. -/
theorem gaussian_quotient_family (b : ℕ) (hb : 0 < b)
    (h3 : b%3=1 ∨ b%3=2) (h4 : b%4=2 ∨ b%4=3) (h5 : b%5=3 ∨ b%5=4) :
    let F := gaussian (b+2) 2
    let B := gaussian 4 2
    let C := gaussian 5 1
    (∀ i, C.coeff i ≤ B.coeff i) ∧ (F*B).degree = (F*C).degree ∧
    C ∣ F ∧ B ∣ F ∧ B*C ∣ F*B-F*C ∧ ((F*B-F*C) /ₘ (B*C)).coeff 3 = -1 := by
  obtain ⟨H,hH⟩ := factor_cert b h3 h4 h5
  have big : gaussian (b+2) 2 = G*g*H := by
    apply gauss_eq
    rw [show b+2-2=b by omega]
    change qFactorial b * qInteger (b+1) * qInteger (b+2) = _
    rw [mul_assoc,hH]
    have f2 : qFactorial 2 = qInteger 2 := by norm_num [qFactorial,qInteger,Finset.sum_range_succ]
    rw [f2]
    ring
  have d0 : (qInteger 2 * G * g).coeff 0 = 1 := by
    norm_num [coeff_mul_0, qInteger, Finset.sum_range_succ, G, g]
  have d1 : (qInteger 2 * G * g).coeff 1 = 3 := by
    norm_num [coeff_mul_1, qInteger, Finset.sum_range_succ, G, g, coeff_X_pow, coeff_one]
  have h0 := congrArg (fun p : P => p.coeff 0) hH
  have h1 := congrArg (fun p : P => p.coeff 1) hH
  have q1 := qlow (n:=b+1) (by omega)
  have q2 := qlow (n:=b+2) (by omega)
  simp only [coeff_mul_0,q1.1,q2.1,d0,one_mul] at h0
  simp only [coeff_mul_1,q1.1,q2.1,q1.2,q2.2,d0,d1,one_mul,h0.symm,mul_one] at h1
  dsimp only
  rw [big,small.1,small.2]
  have diff : G = g + X^2 := by unfold G g; ring
  have mG : G.Monic := by unfold G; monicity <;> decide
  have mg : g.Monic := by unfold g; monicity <;> decide
  have dG : G.natDegree = 4 := by unfold G; compute_degree!
  have dg : g.natDegree = 4 := by unfold g; compute_degree!
  have identity : G*g*H*G - G*g*H*g = (G*g)*(X^2*H) := by rw [diff]; ring
  refine ⟨?_, ?_, ⟨G*H, by ring⟩, ⟨g*H, by ring⟩, ⟨_,identity⟩, ?_⟩
  · intro i
    rw [diff,coeff_add,coeff_X_pow]
    split <;> omega
  · simp only [degree_mul,degree_eq_natDegree mG.ne_zero,degree_eq_natDegree mg.ne_zero,dG,dg]
  · rw [identity,mul_divByMonic_cancel_left _ (mG.mul mg)]
    change (X^2 * H).coeff (1+2) = -1
    rw [coeff_X_pow_mul]
    omega

#print axioms gaussian_quotient_family


private lemma coeff_mul_2 (p q : P) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2 + p.coeff 1*q.coeff 1 + p.coeff 2*q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]
  ring

private lemma coeff_mul_3 (p q : P) :
    (p*q).coeff 3 = p.coeff 0*q.coeff 3 + p.coeff 1*q.coeff 2 + p.coeff 2*q.coeff 1 +
      p.coeff 3*q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]
  ring

/-- Arithmetic data for the separate example with strict comparisons. The
replay checks witness factorizations as exact integer polynomials and the
coefficient list data. It does not assume the sign of the desired quotient. -/
structure StrictCertificate (F f U V : Polynomial ℤ) : Prop where
  bigFactorial : qFactorial 27 = (qFactorial 13 * qFactorial 14) * F
  smallFactorial : qFactorial 33 = (qFactorial 7 * qFactorial 26) * f
  bigDiv : F = g * U
  smallDiv : f = G * V
  bigDegree : F.degree = 182
  smallDegree : f.degree = 182
  comparison : ∀ i : Fin 183, f.coeff i ≤ F.coeff i
  strictAtEight : f.coeff 8 < F.coeff 8
  bigLow : F.coeff 0 = 1 ∧ F.coeff 1 = 1 ∧ F.coeff 2 = 2 ∧ F.coeff 3 = 3
  smallLow : f.coeff 0 = 1 ∧ f.coeff 1 = 1 ∧ f.coeff 2 = 2 ∧ f.coeff 3 = 3

private lemma low_multiplier_cubic {F D U : P} (eq : F = D*U)
    (F0 : F.coeff 0 = 1) (F1 : F.coeff 1 = 1) (F2 : F.coeff 2 = 2) (F3 : F.coeff 3 = 3)
    (D0 : D.coeff 0 = 1) (D1 : D.coeff 1 = 1) (D3 : D.coeff 3 = 1) :
    U.coeff 3 = D.coeff 2 := by
  have E0 := congrArg (fun p : P => p.coeff 0) eq
  have E1 := congrArg (fun p : P => p.coeff 1) eq
  have E2 := congrArg (fun p : P => p.coeff 2) eq
  have E3 := congrArg (fun p : P => p.coeff 3) eq
  simp only [coeff_mul_0, F0, D0, one_mul] at E0
  simp only [coeff_mul_1, F1, D0, D1, one_mul, ← E0] at E1
  have U1 : U.coeff 1 = 0 := by omega
  simp only [coeff_mul_2, F2, D0, D1, one_mul, ← E0, U1, mul_one, add_zero] at E2
  simp only [coeff_mul_3, F3, D0, D1, D3, one_mul, ← E0, U1, mul_zero, add_zero] at E3
  omega

/-- The strict comparison example and cubic conclusion follow from finite
arithmetic equalities and coefficient comparisons that can be replayed. -/
theorem strict_quotient_of_certificate {F f U V : P} (h : StrictCertificate F f U V) :
    let F' := gaussian 27 13
    let f' := gaussian 33 7
    let B := gaussian 4 2
    let C := gaussian 5 1
    (∀ i, f'.coeff i ≤ F'.coeff i) ∧ f' ≠ F' ∧
    (∀ i, C.coeff i ≤ B.coeff i) ∧ C ≠ B ∧ (F'*B).degree = (f'*C).degree ∧
    C ∣ F' ∧ B ∣ f' ∧ B*C ∣ F'*B-f'*C ∧ ((F'*B-f'*C) /ₘ (B*C)).coeff 3 = -1 := by
  have eqF : gaussian 27 13 = F := gauss_eq h.bigFactorial
  have eqf : gaussian 33 7 = f := gauss_eq h.smallFactorial
  dsimp only
  rw [eqF,eqf,small.1,small.2]
  have diff : G = g + X^2 := by unfold G g; ring
  have mG : G.Monic := by unfold G; monicity <;> decide
  have mg : g.Monic := by unfold g; monicity <;> decide
  have dG : G.natDegree = 4 := by unfold G; compute_degree!
  have dg : g.natDegree = 4 := by unfold g; compute_degree!
  have iden : F*G-f*g = (G*g)*(U-V) := by rw [h.bigDiv,h.smallDiv]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨U,h.bigDiv⟩, ⟨V,h.smallDiv⟩, ⟨_,iden⟩, ?_⟩
  · intro i
    by_cases hi : i < 183
    · exact h.comparison ⟨i,hi⟩
    · rw [coeff_eq_zero_of_degree_lt (p:=F),coeff_eq_zero_of_degree_lt (p:=f)]
      · rw [h.smallDegree]
        exact_mod_cast (show 182 < i by omega)
      · rw [h.bigDegree]
        exact_mod_cast (show 182 < i by omega)
  · intro e
    simpa [e] using h.strictAtEight
  · intro i
    rw [diff,coeff_add,coeff_X_pow]
    split <;> omega
  · intro e
    have hh := congrArg (fun p : P => p.coeff 2) e
    norm_num [G,g,coeff_X_pow] at hh
  · simp only [degree_mul, h.bigDegree,h.smallDegree,degree_eq_natDegree mG.ne_zero,
      degree_eq_natDegree mg.ne_zero,dG,dg]
  · have u3 := low_multiplier_cubic h.bigDiv h.bigLow.1 h.bigLow.2.1
      h.bigLow.2.2.1 h.bigLow.2.2.2 (by norm_num [g,coeff_X_pow])
      (by norm_num [g,coeff_X_pow,coeff_one,coeff_X]) (by norm_num [g,coeff_X_pow,coeff_one,coeff_X])
    have v3 := low_multiplier_cubic h.smallDiv h.smallLow.1 h.smallLow.2.1
      h.smallLow.2.2.1 h.smallLow.2.2.2 (by norm_num [G,coeff_X_pow])
      (by norm_num [G,coeff_X_pow,coeff_one,coeff_X]) (by norm_num [G,coeff_X_pow,coeff_one,coeff_X])
    rw [iden,mul_divByMonic_cancel_left _ (mG.mul mg),coeff_sub,u3,v3]
    norm_num [G,g,coeff_X_pow,coeff_one]

#print axioms strict_quotient_of_certificate

end KiwiLean.Wave44_3

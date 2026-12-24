module

public import KiwiLean.P5a.DyadicEntropy

/-! # The complete sparse rate sum

The term log n/N is paid on each nonempty group using only the mean
bound on the imbalance. No exceptional selection is required. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset

set_option maxHeartbeats 1000000

variable {V F P K A E D p C L N : ℝ} {n : ℕ}

private theorem subadd_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a+b) ≤ √a + √b := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt ha,sq_sqrt hb]
  linarith only [mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]

noncomputable def mainTerm (A p : ℝ) (j : ℕ) :=
  √(1+log A) * (√((2:ℝ)^j) * p * (1+log (1/p)))

private theorem sparse_rate_term (j : ℕ) (hV : 0 ≤ V) (hF : 0 ≤ F) (hP : 0 ≤ P)
    (hK : 0 ≤ K) (hA : 1 ≤ A) (hE : 0 ≤ E) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : V ≤ F * (K^2 + (2:ℝ)^j * p * K^2)) (hd : V ≤ D) :
    let U := P * p * (1+log (1/p))^2 * (1+log A) + E
    √(V*U) + 16*U ≤
      √(F*P)*K * (entropyRoot A p + mainTerm A p j) +
      (16*P)*(entropyRoot A p)^2 + (√(D*E) + 16*E) := by
  intro U
  let X := entropyRoot A p
  have hx : 0 ≤ X := entropyRoot_nonneg hp hp'
  have hu : U = P*X^2 + E := by unfold U X; rw [entropyRoot_sq hA hp]; ring
  have he : V * U ≤ F * (K^2 + (2:ℝ)^j * p * K^2) * (P*X^2) + D*E := by
    rw [hu,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hv (by positivity))
      (mul_le_mul_of_nonneg_right hd hE)
  have heq : F * (K^2 + (2:ℝ)^j * p * K^2) * (P*X^2) =
      F*P * (K^2 + (2:ℝ)^j * p * K^2) * X^2 := by ring
  rw [heq] at he
  have hD := hV.trans hd
  have hh := (sqrt_le_sqrt he).trans (subadd_sqrt (by positivity) (by positivity))
  rw [sqrt_mul (by positivity : 0 ≤ F*P * (K^2 + (2:ℝ)^j * p * K^2)),
    sqrt_mul (by positivity : 0 ≤ F*P),sqrt_sq hx] at hh
  have h' := subadd_sqrt (sq_nonneg K) (by positivity : 0 ≤ (2:ℝ)^j * p * K^2)
  rw [sqrt_sq hK,sqrt_mul (by positivity : 0 ≤ (2:ℝ)^j*p),sqrt_sq hK,
    sqrt_mul (by positivity : 0 ≤ (2:ℝ)^j)] at h'
  have hm : √((2:ℝ)^j) * √p * X = mainTerm A p j := by
    unfold X entropyRoot mainTerm
    have hpp := mul_self_sqrt hp
    calc
      _ = √(1+log A) * (√((2:ℝ)^j) * (√p*√p) * (1+log (1/p))) := by ring
      _ = _ := by rw [hpp]
  change _ ≤ √(F*P)*K * (X + mainTerm A p j) + (16*P)*X^2 + _
  rw [← hm]
  have h₁ := mul_le_mul_of_nonneg_left h' (mul_nonneg (sqrt_nonneg (F*P)) hx)
  have h₂ := congrArg (fun r : ℝ => 16*r) hu
  linarith only [hh,h₁,h₂]

/-- At most 8L groups, L^12 ≤ N and the crude variance D ≤ F L^4
suffice to absorb all failure-budget logarithms. -/
theorem logarithmic_rate_sum (hL : 1 ≤ L) (hN : L^12 ≤ N) (hn : (n:ℝ) ≤ 8*L)
    (hF : 0 ≤ F) (hd : D ≤ F*L^4) :
    n * (√(D*(L/N)) + 16*(L/N)) ≤ 8*(√F+16) := by
  have hL' := zero_lt_one.trans_le hL
  have hN' := (by positivity : 0 < L^12).trans_le hN
  have h₁ : L * (L/N) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hN',one_mul,← sq]
    exact (pow_le_pow_right₀ hL (by decide : 2 ≤ 12)).trans hN
  have h₂ : L * √(D*(L/N)) ≤ √F := by
    conv_lhs => lhs; rw [← sqrt_sq hL'.le]
    rw [← sqrt_mul (sq_nonneg L)]
    apply sqrt_le_sqrt
    calc
      _ ≤ L^2 * (F*L^4 * (L/N)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hd (by positivity)) (sq_nonneg _)
      _ = F * (L^7 / N) := by ring
      _ ≤ F := mul_le_of_le_one_right hF ((div_le_one hN').mpr
        ((pow_le_pow_right₀ hL (by decide : 7 ≤ 12)).trans hN))
  have h₃ := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ √(D*(L/N)) + 16*(L/N))
  linarith only [h₁,h₂,h₃]

noncomputable def mainConstant (C : ℝ) :=
  16 * C^(7/8:ℝ) / (1 - (2:ℝ)^(-1/12:ℝ))

noncomputable def sparseSumConstant (C F P : ℝ) :=
  56 * (√(F*P)*(entropyConstant C + mainConstant C) +
    16*P*(entropyConstant C)^2 + 8*(√F + 16))

theorem sparse_rate_sum {p V : ℕ → ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hF : 0 ≤ F) (hK : 1 ≤ K) (hL : 1 ≤ L) (hN : L^12 ≤ N) (hn : (n:ℝ) ≤ 8*L)
    (hp : ∀ j < n, 0 ≤ p j) (hp' : ∀ j < n, p j ≤ 1)
    (hsize : ∀ j < n, p j ≤ C * A^(1/3:ℝ) * ((2:ℝ)^j)^(-2/3:ℝ))
    (hV : ∀ j < n, 0 ≤ V j)
    (hv : ∀ j < n, V j ≤ F * (K^2 + (2:ℝ)^j * p j * K^2))
    (hd : ∀ j < n, V j ≤ F*L^4) :
    let U := fun j => P * p j * (1+log (1/p j))^2 * (1+log A) + L/N
    (∑ j ∈ range n, 56 * (√(V j * U j) + 16*U j)) ≤ sparseSumConstant C F P * K * √A := by
  intro U
  have hpos := zero_le_one.trans hK
  have hL' := zero_lt_one.trans_le hL
  have hN' := (by positivity : 0 < L^12).trans_le hN
  have he : 0 ≤ L/N := by positivity
  obtain ⟨h₁,h₂⟩ := entropy_sums hA hC hp hp' hsize
  have h₃ : (∑ j ∈ range n, mainTerm A (p j) j) ≤ mainConstant C * √A := by
    unfold mainTerm mainConstant
    rw [← mul_sum]
    exact dyadic_comparison_sum hA hC hp hsize
  have h₄ := logarithmic_rate_sum (D := F*L^4) hL hN hn hF le_rfl
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := range n) fun i hi =>
    let hj := mem_range.mp hi
    sparse_rate_term i (hV i hj) hF hP hpos hA he (hp i hj) (hp' i hj)
      (hv i hj) (hd i hj)) (by norm_num : (0:ℝ) ≤ 56)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul]
  have ht := mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (by positivity : 0 ≤ √(F*P)*K)
  have hu := mul_le_mul_of_nonneg_left (h₂.trans (le_mul_of_one_le_left (by positivity) hK))
    (by positivity : 0 ≤ 16*P)
  have hw := h₄.trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le hK (Real.one_le_sqrt.mpr hA)))
  unfold sparseSumConstant
  linarith only [ht,hu,hw]

end KiwiLean.P5a.SparseReplay

import KiwiLean.R209.AuxiliarySuffixCounting
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# R209: normalized loss budget for auxiliary existence

With q=p^32 and beta=1-p^(-2), normalize all bad suffix losses by q
times the previous good-word count. Group lengths by the quotient that
determines h. The geometric estimate is finite and uniform in n.
-/

namespace KiwiLean.R209

noncomputable def auxBeta (p : ℕ) : ℝ := 1 - 1 / (p : ℝ) ^ 2

noncomputable def auxLossWeight (p m : ℕ) : ℝ :=
  (m : ℝ) * (m.choose (auxWitnessSize p m) : ℝ) ^ 2 *
    (((p : ℝ) ^ 32)⁻¹) ^ (auxWitnessSize p m) * (auxBeta p)⁻¹ ^ (m - 1)

private theorem aux_real_p_ge {p : ℕ} (hp : 2 ≤ p) : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp

private theorem aux_real_p_pos {p : ℕ} (hp : 2 ≤ p) : (0 : ℝ) < (p : ℝ) :=
  (by norm_num : (0 : ℝ) < 2).trans_le (aux_real_p_ge hp)

private theorem aux_p_sq_ge {p : ℕ} (hp : 2 ≤ p) : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by
  exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) (aux_real_p_ge hp) _)

theorem auxBeta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < auxBeta p := by
  unfold auxBeta
  have denom : 0 < (p : ℝ) ^ 2 := pow_pos (aux_real_p_pos hp) _
  exact sub_pos.2 ((div_lt_iff₀ denom).2 (by have := aux_p_sq_ge hp; linarith))

theorem auxBeta_le_one (p : ℕ) : auxBeta p ≤ 1 :=
  sub_le_self _ (by positivity)

theorem auxLossWeight_nonneg {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : 0 ≤ auxLossWeight p m := by
  unfold auxLossWeight
  have := auxBeta_pos hp
  positivity

private theorem auxBeta_inv_eq {p : ℕ} (hp : 2 ≤ p) :
    (auxBeta p)⁻¹ = 1 + 1 / ((p : ℝ) ^ 2 - 1) := by
  have pp := aux_real_p_pos hp
  have pd : 0 < (p : ℝ) ^ 2 - 1 := by have := aux_p_sq_ge hp; linarith
  have frac : auxBeta p = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 := by
    unfold auxBeta
    field_simp [pp.ne']
  rw [frac, inv_div]
  field_simp [pd.ne']
  ring

private theorem auxBeta_inv_pow_le {p m : ℕ} (hp : 2 ≤ p) (positive : 0 < m) :
    (auxBeta p)⁻¹ ^ (m - 1) ≤ (9 : ℝ) ^ (auxWitnessSize p m) := by
  let P := p ^ 2
  let h := auxWitnessSize p m
  have Ppos : 0 < P := pow_pos (by omega : 0 < p) 2
  have denPos : 0 < (P : ℝ) - 1 := by
    have a := aux_p_sq_ge hp
    simpa only [P, Nat.cast_pow] using (show 0 < (p : ℝ) ^ 2 - 1 from by linarith)
  have base : ((auxBeta p)⁻¹) ^ P ≤ (9 : ℝ) := by
    calc
      ((auxBeta p)⁻¹) ^ P = (1 + 1 / ((P : ℝ) - 1)) ^ P := by
        rw [auxBeta_inv_eq hp]
        simp only [P, Nat.cast_pow]
      _ ≤ (Real.exp (1 / ((P : ℝ) - 1))) ^ P :=
        pow_le_pow_left₀ (by positivity)
          (by simpa only [add_comm] using (Real.add_one_le_exp (1 / ((P : ℝ) - 1)))) P
      _ = Real.exp ((P : ℝ) / ((P : ℝ) - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (2 : ℝ) := Real.exp_le_exp.2 ((div_le_iff₀ denPos).2 (by
        have ge : (4 : ℝ) ≤ (P : ℝ) := by simpa only [P, Nat.cast_pow] using aux_p_sq_ge hp
        linarith))
      _ = Real.exp (1 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 9 := by
        have sq := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
        norm_num at sq ⊢
        exact sq
  have len : m - 1 ≤ h * P :=
    (Nat.sub_le _ _).trans (length_le_auxWitnessSize_mul Ppos positive)
  calc
    (auxBeta p)⁻¹ ^ (m - 1) ≤ (auxBeta p)⁻¹ ^ (h * P) :=
      pow_le_pow_right₀ ((one_le_inv₀ (auxBeta_pos hp)).2 (auxBeta_le_one p)) len
    _ = (((auxBeta p)⁻¹) ^ P) ^ h := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (9 : ℝ) ^ h := pow_le_pow_left₀ (by have := auxBeta_pos hp; positivity) base _

private theorem aux_choose_bound {p m : ℕ} (hp : 2 ≤ p) (positive : 0 < m) :
    (m.choose (auxWitnessSize p m) : ℝ) ≤ (3 * (p : ℝ) ^ 2) ^ (auxWitnessSize p m) := by
  let h := auxWitnessSize p m
  have factPos : (0 : ℝ) < (h.factorial : ℝ) := by positivity
  have pPos : 0 < p := by omega
  have length : (m : ℝ) ≤ (p : ℝ) ^ 2 * (h : ℝ) := by
    have := length_le_auxWitnessSize_mul (pow_pos pPos 2) positive
    exact_mod_cast (Nat.mul_comm _ _ ▸ this)
  have factorialBound : (h : ℝ) ^ h / (h.factorial : ℝ) ≤ (3 : ℝ) ^ h := by
    calc
      _ ≤ Real.exp (h : ℝ) := Real.pow_div_factorial_le_exp (h : ℝ) (by positivity) h
      _ = Real.exp (1 : ℝ) ^ h := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  calc
    (m.choose h : ℝ) ≤ (m : ℝ) ^ h / (h.factorial : ℝ) := Nat.choose_le_pow_div h m
    _ ≤ ((p : ℝ) ^ 2 * (h : ℝ)) ^ h / (h.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) length _) factPos.le
    _ = ((p : ℝ) ^ 2) ^ h * ((h : ℝ) ^ h / (h.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
    _ ≤ ((p : ℝ) ^ 2) ^ h * (3 : ℝ) ^ h := mul_le_mul_of_nonneg_left factorialBound (by positivity)
    _ = (3 * (p : ℝ) ^ 2) ^ h := by rw [mul_pow, mul_comm]

noncomputable def auxDecay (p : ℕ) : ℝ := ((p : ℝ) ^ 20)⁻¹

private theorem auxDecay_nonneg (p : ℕ) : 0 ≤ auxDecay p := by unfold auxDecay; positivity

private theorem auxLossWeight_pointwise {p m : ℕ} (hp : 2 ≤ p) (positive : 0 < m) :
    auxLossWeight p m ≤ ((p : ℝ) ^ 2) * (auxWitnessSize p m : ℝ) * auxDecay p ^ (auxWitnessSize p m) := by
  let h := auxWitnessSize p m
  have pp := aux_real_p_pos hp
  have pPos : 0 < p := by omega
  have beta := auxBeta_pos hp
  have length : (m : ℝ) ≤ (p : ℝ) ^ 2 * (h : ℝ) := by
    have := length_le_auxWitnessSize_mul (pow_pos pPos 2) positive
    exact_mod_cast (Nat.mul_comm _ _ ▸ this)
  have smallBase : (3 * (p : ℝ) ^ 2) ^ 2 * (((p : ℝ) ^ 32)⁻¹) * 9 ≤ auxDecay p := by
    have power : (81 : ℝ) ≤ (p : ℝ) ^ 8 :=
      (by norm_num : (81 : ℝ) ≤ (2 : ℝ) ^ 8).trans
        (pow_le_pow_left₀ (by norm_num) (aux_real_p_ge hp) _)
    calc
      _ = 81 * (p : ℝ) ^ 4 / (p : ℝ) ^ 32 := by ring
      _ ≤ (p : ℝ) ^ 8 * (p : ℝ) ^ 4 / (p : ℝ) ^ 32 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right power (by positivity)) (by positivity)
      _ = _ := by unfold auxDecay; field_simp [pp.ne']
  change (m : ℝ) * (m.choose h : ℝ) ^ 2 * (((p : ℝ) ^ 32)⁻¹) ^ h *
    (auxBeta p)⁻¹ ^ (m - 1) ≤ _
  calc
    _ ≤ ((p : ℝ) ^ 2 * (h : ℝ)) * (((3 * (p : ℝ) ^ 2) ^ h) ^ 2) *
        (((p : ℝ) ^ 32)⁻¹) ^ h * (9 : ℝ) ^ h := by
      gcongr
      · exact aux_choose_bound hp positive
      · exact auxBeta_inv_pow_le hp positive
    _ = ((p : ℝ) ^ 2 * (h : ℝ)) * (((3 * (p : ℝ) ^ 2) ^ 2 * (((p : ℝ) ^ 32)⁻¹) * 9) ^ h) := by
      have commutePow : (((3 * (p : ℝ) ^ 2) ^ h) ^ 2) = (((3 * (p : ℝ) ^ 2) ^ 2) ^ h) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm h 2]
      rw [commutePow, mul_pow ((3 * (p : ℝ) ^ 2) ^ 2 * (((p : ℝ) ^ 32)⁻¹)) (9 : ℝ) h,
        mul_pow ((3 * (p : ℝ) ^ 2) ^ 2) (((p : ℝ) ^ 32)⁻¹) h]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) smallBase _) (by positivity)

private theorem aux_linear_geometric_sum {a : ℝ} (positive : 0 ≤ a) (small : a ≤ 1 / 4) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * a ^ (j + 1) ≤ 2 * a := by
  have jBound (j : ℕ) : j + 1 ≤ 2 ^ j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have series : ∑ j ∈ Finset.range n, (2 * a) ^ j ≤ 2 := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < 1 - 2 * a)).1
    rw [mul_comm (1 - 2 * a) (∑ j ∈ Finset.range n, (2 * a) ^ j),
      geom_sum_mul_of_le_one (by linarith : 2 * a ≤ 1)]
    nlinarith [pow_nonneg (show 0 ≤ 2 * a by positivity) n]
  calc
    _ ≤ ∑ j ∈ Finset.range n, a * (2 * a) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      have castBound : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast jBound j
      calc
        _ ≤ (2 : ℝ) ^ j * a ^ (j + 1) := mul_le_mul_of_nonneg_right castBound (by positivity)
        _ = _ := by rw [mul_pow, pow_succ]; ring
    _ = a * ∑ j ∈ Finset.range n, (2 * a) ^ j := by rw [Finset.mul_sum]
    _ ≤ a * 2 := mul_le_mul_of_nonneg_left series positive
    _ = _ := mul_comm _ _

/-- Uniform bound on the normalized cost of suffixes of lengths 2,…,n+1. -/
theorem auxLossWeight_sum_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∑ i : Fin n, auxLossWeight p (i.val + 2)) ≤ 1 / (p : ℝ) ^ 2 := by
  classical
  let P := p ^ 2
  let a := auxDecay p
  have pPos : 0 < p := by omega
  have Ppos : 0 < P := pow_pos pPos 2
  have pp := aux_real_p_pos hp
  have pGe := aux_real_p_ge hp
  have aSmall : a ≤ 1 / 4 := by
    change ((p : ℝ) ^ 20)⁻¹ ≤ 1 / 4
    rw [← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 20).trans (pow_le_pow_left₀ (by norm_num) pGe _)
  let box := (Finset.range (n + 1)).product (Finset.range P)
  let encode (i : Fin n) : ℕ × ℕ := ((i.val + 1) / P, (i.val + 1) % P)
  let charge (z : ℕ × ℕ) : ℝ := (P : ℝ) * ((z.1 + 1 : ℕ) : ℝ) * a ^ (z.1 + 1)
  have encInject : Function.Injective encode := by
    intro i j same
    have quotient : (i.val + 1) / P = (j.val + 1) / P := congrArg Prod.fst same
    have remainder : (i.val + 1) % P = (j.val + 1) % P := congrArg Prod.snd same
    have iForm := Nat.mod_add_div (i.val + 1) P
    have jForm := Nat.mod_add_div (j.val + 1) P
    rw [quotient, remainder, jForm] at iForm
    exact Fin.ext (by omega)
  have placement : Finset.univ.image encode ⊆ box := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    apply Finset.mem_product.2
    refine ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 (Nat.mod_lt _ Ppos)⟩
    have := Nat.div_le_self (i.val + 1) P
    have := i.isLt
    change (i.val + 1) / P < n + 1
    omega
  have chargeUpper (i : Fin n) : auxLossWeight p (i.val + 2) ≤ charge (encode i) := by
    have eq : auxWitnessSize p (i.val + 2) = (encode i).1 + 1 := by
      unfold auxWitnessSize encode P
      congr 2
    simpa only [charge, ← eq, P, Nat.cast_pow, a] using auxLossWeight_pointwise hp (by omega : 0 < i.val+2)
  calc
    _ ≤ ∑ z ∈ box, charge z :=
      Finset.sum_le_sum_of_injOn encode encInject.injOn placement (fun i _ => chargeUpper i)
        (fun z _ _ => by have := auxDecay_nonneg p; positivity)
    _ = (P : ℝ) ^ 2 * ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℝ) * a ^ (j + 1) := by
      have rectangular : ∑ z ∈ box, charge z =
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range P, charge (j, k) :=
        Finset.sum_product (Finset.range (n + 1)) (Finset.range P) charge
      rw [rectangular]
      simp only [charge, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ (P : ℝ) ^ 2 * (2 * a) :=
      mul_le_mul_of_nonneg_left (aux_linear_geometric_sum (auxDecay_nonneg p) aSmall _) (by positivity)
    _ = 2 / (p : ℝ) ^ 16 := by simp only [P, Nat.cast_pow, a, auxDecay]; field_simp [pp.ne']
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have large : (2 : ℝ) ≤ (p : ℝ) ^ 14 :=
        (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 14).trans (pow_le_pow_left₀ (by norm_num) pGe _)
      have step := mul_le_mul_of_nonneg_right large (sq_nonneg (p : ℝ))
      simpa only [one_mul, ← pow_add] using step

end KiwiLean.R209

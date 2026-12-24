import KiwiLean.R007.TiltedMGF

/-! # Dyadic estimates for the linear part of the sparse-cut test -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

private theorem rise (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ j ∈ S, x*2^j)^2 ≤ 4 * ∑ j ∈ S, (x*2^j)^2 := by
  suffices H : (∑ j ∈ S, x*2^j)^2 ≤ 4 * ∑ j ∈ S, (x*2^j)^2 ∧
      ∀ r : ℕ, (∀ j ∈ S, j < r) → (∑ j ∈ S, x*2^j) ≤ x*2^r from H.1
  induction S using Finset.induction_on_max with
  | empty => simp; positivity
  | insert j S hj ih =>
    have hn (k : ℕ) (hk : k ∈ S) := hj k hk
    have hne : j ∉ S := fun h => lt_irrefl _ (hn _ h)
    rw [sum_insert hne,sum_insert hne]
    have hle := ih.2 j hj
    constructor
    · nlinarith only [ih.1,mul_le_mul_of_nonneg_left hle (show 0 ≤ x*2^j by positivity),
        sq_nonneg (x*2^j)]
    intro r hr
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show j+1 ≤ r from hr j (mem_insert_self ..))) hx
    rw [pow_succ] at hp
    linarith

private theorem fall (S : Finset ℕ) :
    (∑ j ∈ S, (1/2:ℝ)^j)^2 ≤ 4 * ∑ j ∈ S, ((1/2:ℝ)^j)^2 ∧
      ∀ r : ℕ, (∀ j ∈ S, r ≤ j) → (∑ j ∈ S, (1/2:ℝ)^j) ≤ 2*(1/2:ℝ)^r := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert j S hj ih =>
    have hne : j ∉ S := fun h => lt_irrefl _ (hj _ h)
    rw [sum_insert hne,sum_insert hne]
    have hle := ih.2 (j+1) hj
    rw [pow_succ] at hle
    constructor
    · nlinarith only [ih.1,mul_le_mul_of_nonneg_left hle (show 0 ≤ (1/2:ℝ)^j by positivity),
        sq_nonneg ((1/2:ℝ)^j)]
    intro r hr
    have hp := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      (hr j (mem_insert_self ..))
    linarith

def envelope (j i : ℕ) := cutW (4*4^j) i / 2^j

theorem envelope_formula (j i : ℕ) :
    envelope j i = min (4/((i:ℝ)+1)*2^j) ((1/2:ℝ)^j) := by
  unfold envelope cutW
  rw [← min_div_div_right (by positivity),min_comm,div_pow,one_pow]
  congr 1
  push_cast
  rw [show (4:ℝ)^j = (2^j)^2 by rw [← pow_mul,mul_comm j,pow_mul]; norm_num]
  field_simp

theorem envelope_sq (S : Finset ℕ) (i : ℕ) :
    (∑ j ∈ S, envelope j i)^2 ≤ 8 * ∑ j ∈ S, (envelope j i)^2 := by
  let x := 4/((i:ℝ)+1)
  let p (j : ℕ) := x*2^j ≤ (1/2:ℝ)^j
  let A := S.filter p
  let B := S.filter (fun j => ¬ p j)
  have he (f : ℝ → ℝ) : (∑ j ∈ S, f (envelope j i)) =
      (∑ j ∈ A, f (x*2^j)) + ∑ j ∈ B, f ((1/2:ℝ)^j) := by
    rw [← sum_filter_add_sum_filter_not S p]
    congr 1
    · apply sum_congr rfl
      intro j hj
      rw [envelope_formula,min_eq_left (show 4/((i:ℝ)+1)*2^j ≤ (1/2:ℝ)^j from (mem_filter.mp hj).2)]
    · apply sum_congr rfl
      intro j hj
      rw [envelope_formula,min_eq_right (le_of_not_ge (show ¬4/((i:ℝ)+1)*2^j ≤ (1/2:ℝ)^j from (mem_filter.mp hj).2))]
  rw [he (fun x => x),he (fun x => x^2)]
  nlinarith only [rise A (show 0 ≤ x by unfold x; positivity),(fall B).1,
    sq_nonneg ((∑ j ∈ A, x*2^j) - ∑ j ∈ B, (1/2:ℝ)^j)]

theorem envelope_energy (j d : ℕ) :
    (∑ i : Fin d, (envelope j i.val)^2) ≤ 16 := by
  let k := 4*4^j
  have hp : 0 < k := by unfold k; positivity
  have he := outside_sq k k k d hp (by nlinarith)
  have hz (i : ℕ) : windowW k k k i = 0 := by unfold windowW; split <;> first | rfl | omega
  simp only [hz,sub_zero] at he
  simp only [envelope,div_pow,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  have he' : (k:ℝ) = 4*((2:ℝ)^j)^2 := by
    unfold k
    push_cast
    rw [← pow_mul,mul_comm j,pow_mul]
    norm_num
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hp
  change (∑ i : Fin d, (cutW k i.val)^2) ≤ _
  linarith

def totalW (m i : ℕ) :=
  ∑ j ∈ range m, (cutW (4^j) i + cutW (2*4^j) i + cutW (3*4^j) i + cutW (4*4^j) i) / 2^j

theorem totalW_bound (m i : ℕ) : |totalW m i| ≤ 4 * ∑ j ∈ range m, envelope j i := by
  rw [totalW,abs_of_nonneg (by unfold cutW; positivity),mul_sum]
  apply sum_le_sum
  intro j _
  have h (a : ℕ) (ha : a ≤ 4*4^j) : cutW a i ≤ cutW (4*4^j) i :=
    min_le_min le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity))
  rw [envelope,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [h (4^j) (by omega),h (2*4^j) (by omega),h (3*4^j) (by omega)]

theorem totalW_max (m i : ℕ) : |totalW m i| ≤ 8 := by
  apply (totalW_bound _ _).trans
  have hh (j : ℕ) : envelope j i ≤ (1/2:ℝ)^j := by rw [envelope_formula]; exact min_le_right ..
  have he := (sum_le_sum (s:=range m) (fun j _ => hh j)).trans
    ((fall (range m)).2 0 (fun _ _ => Nat.zero_le _))
  norm_num at he
  linarith

theorem totalW_sq (m d : ℕ) :
    (∑ i : Fin d, totalW m i.val ^ 2) ≤ 2048*m := by
  have he (i : ℕ) : totalW m i ^ 2 ≤ 128 * ∑ j ∈ range m, envelope j i ^ 2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (totalW_bound m i) 2
    rw [sq_abs] at ht
    nlinarith only [ht,envelope_sq (range m) i]
  apply (sum_le_sum (s:=univ) (fun i : Fin d => fun _ => he i.val)).trans
  rw [← mul_sum,sum_comm]
  have ht := sum_le_sum (s:=range m) (fun j _ => envelope_energy j d)
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  linarith

#print axioms totalW_sq
end KiwiLean.R007.Switch.Pressure

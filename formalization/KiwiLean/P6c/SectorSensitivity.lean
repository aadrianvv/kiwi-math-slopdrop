import Mathlib

/-! Quantitative stability of the finite sector product under bounded
changes in the degrees. The normalization is chosen so that a fixed-size
degree change costs order one over the population size. -/

namespace KiwiLean.P6c
open Finset

private theorem abs_mul_prod_le {I : Type} (s : Finset I) (f : I → ℝ)
    (M : ℝ) (hf : ∀ i ∈ s, |f i| ≤ M) :
    |∏ i ∈ s, f i| ≤ M^s.card := by
  rw [Finset.abs_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hf

/-- Bounded differences in each factor imply an explicit finite product
bound, with no Taylor remainder or infinite limit. -/
theorem finite_product_sensitivity {I : Type} (s : Finset I) (f g : I → ℝ)
    (M ε : ℝ) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M)
    (hfg : ∀ i ∈ s, |f i-g i| ≤ ε) :
    |(∏ i ∈ s, f i)-(∏ i ∈ s, g i)| ≤ (s.card:ℝ)*ε*M^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (mem_insert_self _ _)
    have hga := hg a (mem_insert_self _ _)
    have hda := hfg a (mem_insert_self _ _)
    have HF (i : I) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    have HG (i : I) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
    have HD (i : I) (hi : i ∈ s) := hfg i (mem_insert_of_mem hi)
    have hIH := ih HF HG HD
    have hg' := abs_mul_prod_le s g M HG
    let F := ∏ i ∈ s, f i
    let G := ∏ i ∈ s, g i
    change |G| ≤ _ at hg'
    change |F-G| ≤ _ at hIH
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    change |f a*F-g a*G| ≤ _
    rw [show f a*F-g a*G = f a*(F-G)+(f a-g a)*G by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have H₁ := mul_le_mul hfa hIH (abs_nonneg _) (show 0 ≤ M by linarith)
    have H₂ := mul_le_mul hda hg' (abs_nonneg _) hε
    have H₃ : ε*M^s.card ≤ ε*M^(s.card+1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (Nat.le_succ _)) hε
    calc
      _ ≤ M*((s.card:ℝ)*ε*M^s.card)+ε*M^(s.card+1) :=
        add_le_add H₁ (H₂.trans H₃)
      _ = _ := by push_cast; rw [pow_succ]; ring

/-- A scaled reciprocal is stable under an additive change of denominator
when both denominators have a common positive lower bound. -/
theorem scaled_reciprocal_sensitivity (x y m N K : ℝ)
    (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) (hN : 0 ≤ N)
    (hxy : |x-y| ≤ K) :
    |N/x-N/y| ≤ N*K/m^2 := by
  have hx' := hm.trans_le hx
  have hy' := hm.trans_le hy
  rw [show N/x-N/y = N*(y-x)/(x*y) by field_simp]
  rw [abs_div,abs_mul,abs_of_nonneg hN,abs_sub_comm y x,abs_of_pos (mul_pos hx' hy')]
  have hK := (abs_nonneg _).trans hxy
  calc
    _ ≤ N*K/(x*y) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hN)
      (mul_nonneg hx'.le hy'.le)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hN hK) (pow_pos hm _) (by
      rw [pow_two]
      exact mul_le_mul hx hy hm.le hx'.le)

/-- If every degree changes by at most K, the maximum degree in any pref
also changes by at most K. Both directions are stated to stay in ℕ. -/
theorem prefix_max_sensitivity {I : Type} (s : Finset I) (d d' : I → ℕ) (K : ℕ)
    (h : ∀ i ∈ s, d i ≤ d' i+K ∧ d' i ≤ d i+K) :
    s.sup d ≤ s.sup d'+K ∧ s.sup d' ≤ s.sup d+K := by
  constructor
  · exact Finset.sup_le fun i hi ↦ (h i hi).1.trans (Nat.add_le_add_right (Finset.le_sup hi) _)
  · exact Finset.sup_le fun i hi ↦ (h i hi).2.trans (Nat.add_le_add_right (Finset.le_sup hi) _)

#print axioms finite_product_sensitivity
#print axioms scaled_reciprocal_sensitivity
#print axioms prefix_max_sensitivity

/-- For a sector with prescribed prefixes, a uniform bound on the degree
changes bounds the scaled product. For denominators at least δN and fixed K,
the right-hand side is O(1/N) after scaling each reciprocal by N. -/
theorem prefix_sector_sensitivity {I A : Type} (s : Finset I)
    (pref : I → Finset A) (offset : I → ℕ) (d d' : A → ℕ) (K : ℕ)
    (N m M : ℝ) (hN : 0 ≤ N) (hm : 0 < m) (hM : 1 ≤ M)
    (hNM : N/m ≤ M)
    (hd : ∀ a, d a ≤ d' a+K ∧ d' a ≤ d a+K)
    (hlo : ∀ i ∈ s, m ≤ (offset i:ℝ)+(pref i).sup d)
    (hlo' : ∀ i ∈ s, m ≤ (offset i:ℝ)+(pref i).sup d') :
    |(∏ i ∈ s, N/((offset i:ℝ)+(pref i).sup d)) -
       (∏ i ∈ s, N/((offset i:ℝ)+(pref i).sup d'))| ≤
      (s.card:ℝ)*(N*K/m^2)*M^s.card := by
  let x (i : I) := (offset i:ℝ)+(pref i).sup d
  let y (i : I) := (offset i:ℝ)+(pref i).sup d'
  apply finite_product_sensitivity s (fun i ↦ N/x i) (fun i ↦ N/y i) M _
    hM (by positivity)
  · intro i hi
    have H : 0 < x i := hm.trans_le (hlo i hi)
    rw [abs_of_nonneg (div_nonneg hN H.le)]
    exact (div_le_div_of_nonneg_left hN hm (hlo i hi)).trans hNM
  · intro i hi
    have H : 0 < y i := hm.trans_le (hlo' i hi)
    rw [abs_of_nonneg (div_nonneg hN H.le)]
    exact (div_le_div_of_nonneg_left hN hm (hlo' i hi)).trans hNM
  · intro i hi
    have H := prefix_max_sensitivity (pref i) d d' K (fun a _ ↦ hd a)
    have H₁ : (↑((pref i).sup d):ℝ) ≤ (↑((pref i).sup d'):ℝ)+K := by exact_mod_cast H.1
    have H₂ : (↑((pref i).sup d'):ℝ) ≤ (↑((pref i).sup d):ℝ)+K := by exact_mod_cast H.2
    have hdiff : |x i-y i| ≤ (K:ℝ) := by
      rw [abs_le]
      dsimp [x,y]
      constructor <;> linarith
    exact scaled_reciprocal_sensitivity (x i) (y i) m N K hm (hlo i hi) (hlo' i hi) hN hdiff

#print axioms prefix_sector_sensitivity
end KiwiLean.P6c

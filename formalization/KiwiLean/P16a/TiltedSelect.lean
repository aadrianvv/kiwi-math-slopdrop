module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Simultaneous selection by a uniform bound and weights centered at
the predicted prime scale. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real

namespace Tilted

private lemma offset_sum (S : Finset ℕ) (u : ℕ → ℝ) (g : ℕ → ℕ)
    (hi : Set.InjOn g ↑S) (hu : ∀ i ∈ S, (g i:ℝ) ≤ u i) :
    ∑ i ∈ S, exp (-(u i)/200) ≤ 201 := by
  let q := exp (-(1/200))
  have hq : 0 < q := exp_pos _
  have hq' : q ≤ 200/201 := by
    unfold q
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (1/200)]
  have hq₁ : q < 1 := by linarith
  calc
    _ ≤ ∑ j ∈ S.image g, q^j := by
      rw [sum_image hi]
      refine sum_le_sum fun i hi' => ?_
      unfold q
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr (by linarith [hu i hi'])
    _ ≤ ∑' j : ℕ, q^j :=
      (summable_geometric_of_lt_one hq.le hq₁).sum_le_tsum _ (fun j _ => (pow_pos hq j).le)
    _ ≤ 201 := by
      rw [tsum_geometric_of_lt_one hq.le hq₁, inv_le_iff_one_le_mul₀ (by linarith)]
      linarith

private lemma centered_sum (S : Finset ℕ) (x : ℝ) :
    ∑ i ∈ S, exp (-|(i:ℝ)-x|/200) ≤ 402 := by
  rw [← sum_filter_add_sum_filter_not S (fun i => x ≤ (i:ℝ))]
  have hl (i : ℕ) (hi : i ∈ S.filter (fun i : ℕ => x ≤ (i:ℝ))) : ⌈x⌉₊ ≤ i :=
    Nat.ceil_le.mpr (mem_filter.mp hi).2
  have hr (i : ℕ) (hi : i ∈ S.filter (fun i : ℕ => ¬ x ≤ (i:ℝ))) : i ≤ ⌊x⌋₊ :=
    Nat.le_floor (not_le.mp (mem_filter.mp hi).2).le
  rw [show (402:ℝ) = 201+201 by norm_num]
  apply add_le_add
  · apply offset_sum _ (fun i => |(i:ℝ)-x|) (fun i => i - ⌈x⌉₊)
    · intro i hi j hj he
      have := hl i hi
      have := hl j hj
      dsimp at he
      omega
    · intro i hi
      rw [Nat.cast_sub (hl i hi)]
      linarith [Nat.le_ceil x, le_abs_self ((i:ℝ)-x)]
  · apply offset_sum _ (fun i => |(i:ℝ)-x|) (fun i => ⌊x⌋₊ - i)
    · intro i hi j hj he
      have := hr i hi
      have := hr j hj
      dsimp at he
      omega
    · intro i hi
      rw [Nat.cast_sub (hr i hi), abs_sub_comm]
      have hx : 0 ≤ x := (Nat.cast_nonneg i).trans (not_le.mp (mem_filter.mp hi).2).le
      linarith [Nat.floor_le hx, le_abs_self (x-(i:ℝ))]

private noncomputable def weight (μ : ℕ → ℝ) (z : ℕ × ℕ × ℕ) : ℝ :=
  exp (-(z.1:ℝ) - (|(z.2.1:ℝ)-μ z.1|+|(z.2.2:ℝ)-μ z.1|)/200 - 40)

private lemma weight_sum (S : Finset ℕ) (μ : ℕ → ℝ) :
    ∑ z ∈ S ×ˢ S ×ˢ S, weight μ z ≤ 1/2 := by
  have hr : ∑ r ∈ S, exp (-(r:ℝ)) ≤ 201 := by
    refine offset_sum S (fun r => 200*(r:ℝ)) id (fun _ _ _ _ h => h) ?_ |>.trans' ?_
    · intro i _
      simp only [id_eq]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    · refine le_of_eq (sum_congr rfl fun r _ => ?_)
      congr 1
      ring
  let W (r a : ℕ) := exp (-|(a:ℝ)-μ r|/200)
  have hw (r : ℕ) : (∑ a ∈ S, W r a) ≤ 402 :=
    centered_sum S (μ r)
  have hs : (∑ z ∈ S ×ˢ S ×ˢ S, weight μ z) =
      (∑ r ∈ S, exp (-(r:ℝ)) * (∑ a ∈ S, W r a)^2) * exp (-40) := by
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_product, sq, sum_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [weight,W,← exp_add]
    congr 1
    ring
  rw [hs,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have he : (2:ℝ)^40 ≤ exp 40 := by
    have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 40
    rw [← exp_nat_mul] at this
    norm_num at this ⊢
    exact this
  calc
    _ ≤ ∑ r ∈ S, exp (-(r:ℝ)) * 402^2 := by
      refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ?_ (hw r) _) (exp_pos _).le
      exact sum_nonneg fun _ _ => (exp_pos _).le
    _ ≤ 1/2 * exp 40 := by
      rw [← sum_mul]
      linarith

private lemma uniform_sum (S : Finset ℕ) {L : ℝ} (hL : 16 ≤ L)
    (hc : (S.card:ℝ) ≤ 2*L) :
    ∑ _z ∈ S ×ˢ S ×ˢ S, exp (-4*log L) ≤ 1/2 := by
  have hp : 0 < L := by linarith
  have he : exp (-4*log L) = (L^4)⁻¹ := by
    rw [neg_mul, exp_neg, show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,
      exp_nat_mul, exp_log hp]
  rw [sum_const, nsmul_eq_mul, card_product, card_product, Nat.cast_mul,
    Nat.cast_mul, he, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 3
  linarith [mul_le_mul_of_nonneg_right hL (pow_nonneg hp.le 3)]

private lemma large_fiber {ι : Type} (E : Finset ι) (T : Finset (ℕ × ℕ × ℕ))
    (key : ι → ℕ × ℕ × ℕ) (u : ℕ × ℕ × ℕ → ℝ)
    (he : E.Nonempty) (hk : ∀ i ∈ E, key i ∈ T) (hu : ∑ z ∈ T, u z ≤ 1) :
    ∃ z ∈ T, (E.card:ℝ)*u z ≤ #{i ∈ E | key i = z} := by
  obtain ⟨i,hi⟩ := he
  by_contra! h
  have hsum : ∑ z ∈ T, (#{i ∈ E | key i = z}:ℝ) < ∑ z ∈ T, (E.card:ℝ)*u z :=
    sum_lt_sum_of_nonempty ⟨_,hk i hi⟩ h
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem hk,
    ← mul_sum] at hsum
  exact hsum.not_ge (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)

/-- The box of possible integer coordinates need not start at zero.
Each value of r can have its own center for the other two coordinates. -/
theorem select_finite {ι : Type} {L : ℝ} (hL : 16 ≤ L)
    (S : Finset ℕ) (hc : (S.card:ℝ) ≤ 2*L) (μ : ℕ → ℝ)
    (E : Finset ι) (R A B : ι → ℕ) (he : E.Nonempty)
    (h : ∀ i ∈ E, R i ∈ S ∧ A i ∈ S ∧ B i ∈ S) :
    ∃ (r a b : ℕ) (F : Finset ι), F ⊆ E ∧
      (∀ i ∈ F, R i = r ∧ A i = a ∧ B i = b) ∧
      (E.card:ℝ)*exp (-4*log L) ≤ F.card ∧
      (E.card:ℝ)*exp (-(r:ℝ) - (|(a:ℝ)-μ r|+|(b:ℝ)-μ r|)/200 - 40) ≤ F.card := by
  let key (i : ι) := (R i, A i, B i)
  have hk (i : ι) (hi : i ∈ E) : key i ∈ S ×ˢ S ×ˢ S := by
    obtain ⟨hr,ha,hb⟩ := h i hi
    exact mem_product.mpr ⟨hr,mem_product.mpr ⟨ha,hb⟩⟩
  have hs : ∑ z ∈ S ×ˢ S ×ˢ S, (exp (-4*log L) + weight μ z) ≤ 1 := by
    rw [sum_add_distrib]
    linarith [uniform_sum S hL hc, weight_sum S μ]
  obtain ⟨⟨r,a,b⟩,_,hf⟩ := large_fiber E _ key _ he hk hs
  refine ⟨r,a,b,E.filter (fun i => key i = (r,a,b)), filter_subset _ _, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [key,Prod.mk.injEq] using (mem_filter.mp hi).2
  · exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le)
      (Nat.cast_nonneg _)) hf
  · exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le)
      (Nat.cast_nonneg _)) hf

end Tilted
open Tilted

/-- A single fiber meets the uniform and centered size estimates simultaneously. -/
theorem tilted_select {ι : Type} :
    ∀ᶠ n : ℕ in atTop, ∀ (E : Finset ι) (R A B : ι → ℕ), E.Nonempty →
      (∀ i ∈ E, (R i:ℝ) ≤ log n + 1 ∧ (A i:ℝ) ≤ log n + 1 ∧
        (B i:ℝ) ≤ log n + 1) →
      ∃ (r a b : ℕ) (F : Finset ι), F ⊆ E ∧
        (∀ i ∈ F, R i = r ∧ A i = a ∧ B i = b) ∧
        (E.card:ℝ)*exp (-4*log (log n)) ≤ F.card ∧
        (E.card:ℝ)*exp (-(r:ℝ) - (|(a:ℝ)-log n/r|+|(b:ℝ)-log n/r|)/200 - 40) ≤ F.card := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop 16] with n hn
  intro E R A B he h
  let L := log n
  let S := range (⌊L+1⌋₊+1)
  have hk (i : ι) (hi : i ∈ E) : R i ∈ S ∧ A i ∈ S ∧ B i ∈ S := by
    obtain ⟨hr,ha,hb⟩ := h i hi
    have hm (j : ℕ) (hj : (j:ℝ) ≤ L + 1) : j ∈ S :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    exact ⟨hm _ hr,hm _ ha,hm _ hb⟩
  change 16 ≤ L at hn
  have hc : (S.card:ℝ) ≤ 2*L := by
    unfold S
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ L+1)]
  exact select_finite hn S hc (fun r => L/r) E R A B he hk

end KiwiLean.P16a

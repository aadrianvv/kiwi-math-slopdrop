import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KiwiLean.P4b.Gauss
open scoped BigOperators
open Finset
noncomputable section

private theorem abs_floor_diff_le (x y : ℝ) :
    |(⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)| ≤ |x-y| + 1 := by
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  exact abs_le.2 ⟨by linarith [neg_abs_le (x-y)],
    by linarith [le_abs_self (x-y)]⟩

private theorem same_floor {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have he : (⌊x⌋ : ℝ) = (⌊y⌋ : ℝ) := congrArg (fun z : ℤ ↦ (z : ℝ)) h
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem summing_half {κ : ℝ} (hk : 0 < κ) (s : Finset ℤ)
    (u : ℤ → ℤ) (hi : Function.Injective u) (hh : ∀ n ∈ s, 0 ≤ u n) :
    (∑ n ∈ s, Real.exp (-κ * (u n : ℝ))) ≤ (1-Real.exp (-κ))⁻¹ := by
  let v : ℤ → ℕ := fun n ↦ (u n).toNat
  have hc : ∀ n ∈ s, (v n : ℤ) = u n := fun n hn ↦ Int.toNat_of_nonneg (hh n hn)
  have he : Set.InjOn v (↑s : Set ℤ) := by
    intro x hx y hy hxy
    exact hi ((hc x hx).symm.trans ((congrArg (fun n : ℕ ↦ (n : ℤ)) hxy).trans (hc y hy)))
  have hp : Real.exp (-κ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  calc
    (∑ n ∈ s, Real.exp (-κ * (u n : ℝ))) = ∑ n ∈ s, Real.exp (-κ) ^ (v n) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hreal : (v n : ℝ) = (u n : ℝ) := by exact_mod_cast hc n hn
      rw [← Real.exp_nat_mul, hreal, mul_comm]
    _ = ∑ m ∈ s.image v, Real.exp (-κ) ^ m := (Finset.sum_image he).symm
    _ ≤ ∑' m : ℕ, Real.exp (-κ) ^ m :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hp).sum_le_tsum _ (fun n _ ↦ pow_nonneg (Real.exp_nonneg _) n)
    _ = _ := tsum_geometric_of_lt_one (Real.exp_nonneg _) hp

private theorem geometric_rows {κ : ℝ} (hk : 0 < κ) (s : Finset ℤ) (m : ℤ) :
    (∑ n ∈ s, Real.exp (-κ * |(m : ℝ)-(n : ℝ)|)) ≤ 2 * (1-Real.exp (-κ))⁻¹ := by
  classical
  let f : ℤ → ℝ := fun n ↦ Real.exp (-κ * |(m : ℝ)-(n : ℝ)|)
  have hp := summing_half hk (s.filter (fun n ↦ n ≤ m)) (fun n ↦ m-n)
    (fun x y h ↦ by linarith [h]) (fun n hn ↦ sub_nonneg.mpr (mem_filter.1 hn).2)
  have hn := summing_half hk (s.filter (fun n ↦ ¬ n ≤ m)) (fun n ↦ n-m)
    (fun x y h ↦ by linarith [h]) (fun n hn ↦ sub_nonneg.mpr (le_of_not_ge (mem_filter.1 hn).2))
  have ep : ∑ n ∈ s.filter (fun n ↦ n ≤ m), f n =
      ∑ n ∈ s.filter (fun n ↦ n ≤ m), Real.exp (-κ * ((m-n : ℤ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [f, Int.cast_sub, abs_of_nonneg (sub_nonneg.mpr (show (n : ℝ) ≤ m by exact_mod_cast (mem_filter.1 hn).2))]
  have en : ∑ n ∈ s.filter (fun n ↦ ¬ n ≤ m), f n =
      ∑ n ∈ s.filter (fun n ↦ ¬ n ≤ m), Real.exp (-κ * ((n-m : ℤ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hh : (m : ℝ) ≤ n := by exact_mod_cast (le_of_not_ge (mem_filter.1 hn).2 : m ≤ n)
    simp [f, Int.cast_sub, abs_of_nonpos (sub_nonpos.mpr hh), neg_sub]
  rw [← ep] at hp
  rw [← en] at hn
  change _ ≤ _ at hp hn
  change (∑ n ∈ s, f n) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ n ≤ m) f]
  linarith

private theorem schur_finite (s : Finset ℤ) (w : ℤ → ℝ) (F : ℤ → ℤ → ℝ) (C : ℝ)
    (hF : ∀ p q, 0 ≤ F p q) (hs : ∀ p q, F q p = F p q)
    (hr : ∀ p, (∑ q ∈ s, F p q) ≤ C) :
    (∑ p ∈ s, ∑ q ∈ s, w p * w q * F p q) ≤ C * ∑ p ∈ s, (w p)^2 := by
  let G := fun p q ↦ (w p)^2 * F p q
  have he (p q : ℤ) : 2 * (w p * w q * F p q) ≤ G p q + G q p := by
    have hh : 2 * (w p * w q) ≤ (w p)^2 + (w q)^2 := by nlinarith [sq_nonneg (w p - w q)]
    have hh' := mul_le_mul_of_nonneg_right hh (hF p q)
    dsimp [G]
    rw [hs p q]
    nlinarith only [hh']
  have hu : (∑ p ∈ s, ∑ q ∈ s, G p q) ≤ C * ∑ p ∈ s, (w p)^2 := by
    calc
      _ = ∑ p ∈ s, (w p)^2 * (∑ q ∈ s, F p q) := by simp only [G, Finset.mul_sum]
      _ ≤ ∑ p ∈ s, (w p)^2 * C := Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_left (hr p) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have h := Finset.sum_le_sum (s := s) fun p _ ↦ Finset.sum_le_sum (s := s) fun q _ ↦ he p q
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hsym : (∑ p ∈ s, ∑ q ∈ s, G q p) = (∑ p ∈ s, ∑ q ∈ s, G p q) := Finset.sum_comm
  rw [hsym] at h
  linarith

theorem grid_domination {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (t : ι → ℝ) (A B : ι → ι → ℝ),
      (∀ i j, 0 ≤ A i j) →
      (∀ i j, |t i - t j| ≤ 1 → a ≤ A i j) →
      (∀ i j, B i j ≤ b * Real.exp (-κ * |t i - t j|)) →
      ∀ ν : ι → ℝ, (∀ i, 0 ≤ ν i) →
      (∑ i, ∑ j, ν i * ν j * B i j) ≤ C * ∑ i, ∑ j, ν i * ν j * A i j := by
  classical
  let D := 2 * (1-Real.exp (-κ))⁻¹
  let M := b * Real.exp κ
  have he : Real.exp (-κ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hd : 0 < D := by dsimp [D]; exact mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr he))
  have hm : 0 < M := mul_pos hb (Real.exp_pos _)
  refine ⟨M*D/a, by positivity, ?_⟩
  intro ι _ t A B hA hnear hB ν hν
  let m : ι → ℤ := fun i ↦ ⌊t i⌋
  let s : Finset ℤ := Finset.univ.image m
  let w : ℤ → ℝ := fun p ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ m i = p), ν i
  have hs : ∀ i ∈ (Finset.univ : Finset ι), m i ∈ s := by intro i hi; exact Finset.mem_image_of_mem m hi
  have agg (g : ℤ → ℝ) :
      ∑ i, ν i * g (m i) = ∑ p ∈ s, w p * g p := by
    rw [← Finset.sum_fiberwise_of_maps_to hs]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ i ∈ Finset.univ.filter (fun i ↦ m i = p), ν i * g (m i)) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ m i = p), ν i) * g p
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  have collapse (F : ℤ → ℤ → ℝ) :
      (∑ i, ∑ j, ν i * ν j * F (m i) (m j)) = ∑ p ∈ s, ∑ q ∈ s, w p * w q * F p q := by
    calc
      _ = ∑ i, ν i * (∑ j, ν j * F (m i) (m j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, ν i * (∑ q ∈ s, w q * F (m i) q) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [agg]
      _ = ∑ p ∈ s, ∑ q ∈ s, w p * w q * F p q := by
        rw [agg (fun x ↦ ∑ q ∈ s, w q * F x q)]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
  let E : ℤ → ℤ → ℝ := fun p q ↦ if p = q then a else 0
  have hAl : a * (∑ p ∈ s, (w p)^2) ≤ ∑ i, ∑ j, ν i * ν j * A i j := by
    calc
      _ = ∑ p ∈ s, ∑ q ∈ s, w p * w q * E p q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        symm
        rw [Finset.sum_eq_single p]
        · simp [E]; ring
        · intro q _ hn; simp [E, Ne.symm hn]
        · exact fun h ↦ False.elim (h hp)
      _ = ∑ i, ∑ j, ν i * ν j * E (m i) (m j) := (collapse E).symm
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hν i) (hν j))
        by_cases h : m i = m j
        · simpa [E, h] using hnear i j (same_floor h)
        · simpa [E, h] using hA i j
  let F : ℤ → ℤ → ℝ := fun p q ↦ Real.exp (-κ * |(p : ℝ) - (q : ℝ)|)
  have hsym (p q : ℤ) : F q p = F p q := by simp only [F, abs_sub_comm (q : ℝ) (p : ℝ)]
  have hBu : (∑ i, ∑ j, ν i * ν j * B i j) ≤ M * D * ∑ p ∈ s, (w p)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, ν i * ν j * (M * F (m i) (m j)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hν i) (hν j))
          refine (hB i j).trans ?_
          have h := abs_floor_diff_le (t i) (t j)
          dsimp [M,F,m]
          rw [mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ hb.le
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_left h hk.le]
      _ = M * ∑ i, ∑ j, ν i * ν j * F (m i) (m j) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = M * ∑ p ∈ s, ∑ q ∈ s, w p * w q * F p q := by rw [collapse]
      _ ≤ M * (D * ∑ p ∈ s, (w p)^2) := mul_le_mul_of_nonneg_left
          (schur_finite s w F D (fun _ _ ↦ Real.exp_nonneg _) hsym (geometric_rows hk s)) hm.le
      _ = _ := (mul_assoc _ _ _).symm
  exact hBu.trans (by
    have h := mul_le_mul_of_nonneg_left hAl (by positivity : 0 ≤ M*D/a)
    rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt ha)] at h
    exact h)

#print axioms grid_domination

end
end KiwiLean.P4b.Gauss

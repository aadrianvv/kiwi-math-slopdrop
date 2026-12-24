module

public import KiwiLean.S0282.Sphere
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

abbrev Sign (d : ℕ) := Fin d → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

def flip {d : ℕ} (j : Fin d) (σ : Sign d) : Sign d :=
  Function.update σ j (!σ j)

def applySign {d : ℕ} (σ : Sign d) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun j ↦ sign (σ j) * x j

def inner {d : ℕ} (x y : Fin d → ℤ) : ℤ :=
  ∑ j, x j * y j

def signTerm {d : ℕ} (σ τ : Sign d) (x y : Fin d → ℤ) (i j : Fin d) : ℤ :=
  (sign (σ i) * sign (τ i) * (x i * y i)) *
    (sign (σ j) * sign (τ j) * (x j * y j))

lemma flip_apply_same {d : ℕ} (j : Fin d) (σ : Sign d) : flip j σ j = !σ j := by
  simp [flip]

lemma flip_apply_of_ne {d : ℕ} {j k : Fin d} (h : k ≠ j) (σ : Sign d) :
    flip j σ k = σ k := by
  simp [flip, Function.update_of_ne h]

lemma flip_involutive {d : ℕ} (j : Fin d) (σ : Sign d) : flip j (flip j σ) = σ := by
  funext k
  by_cases h : k = j
  · subst k
    simp [flip]
  · simp [flip, Function.update_of_ne h]

lemma flip_ne_self {d : ℕ} (j : Fin d) (σ : Sign d) : flip j σ ≠ σ := by
  intro h
  have hj := congrFun h j
  rw [flip_apply_same] at hj
  exact Bool.not_ne_self _ hj

lemma sign_flip_same {d : ℕ} (j : Fin d) (σ : Sign d) :
    sign (flip j σ j) = -sign (σ j) := by
  cases h : σ j <;> simp [flip, sign, h]

lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

lemma sum_sign_pair_eq_zero_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) (A : ℤ) :
    ∑ σ : Sign d, sign (σ i) * sign (σ j) * A = 0 := by
  classical
  let f : Sign d → ℤ := fun σ ↦ sign (σ i) * sign (σ j) * A
  change ∑ σ, f σ = 0
  refine Finset.sum_involution (s := (Finset.univ : Finset (Sign d))) (f := f)
    (fun σ _ ↦ flip i σ) ?_ (fun σ _ _ ↦ flip_ne_self i σ) (by
      intro σ _
      exact Finset.mem_univ _) (by
      intro σ _
      exact flip_involutive i σ)
  intro σ _
  have hi : sign (flip i σ i) = -sign (σ i) := sign_flip_same i σ
  have hj : flip i σ j = σ j := flip_apply_of_ne hij.symm σ
  dsimp [f]
  rw [hi, hj]
  ring

lemma applySign_involutive {d : ℕ} (σ : Sign d) (x : Fin d → ℤ) :
    applySign σ (applySign σ x) = x := by
  funext j
  dsimp [applySign]
  rw [← mul_assoc, ← pow_two, sign_sq, one_mul]

lemma energy_applySign {d : ℕ} (σ : Sign d) (x : Fin d → ℤ) :
    energy (applySign σ x) = energy x := by
  classical
  unfold energy
  apply Finset.sum_congr rfl
  intro j _
  have hsign : (sign (σ j)).natAbs = 1 := by
    cases h : σ j <;> norm_num [sign, h]
  dsimp [applySign]
  rw [Int.natAbs_mul, hsign, one_mul]

lemma applySign_mem_box {m d : ℕ} {x : Fin d → ℤ} (hx : x ∈ box m d)
    (σ : Sign d) : applySign σ x ∈ box m d := by
  rw [mem_box_iff_abs_le] at hx ⊢
  intro j
  have h := hx j
  have hsign : |sign (σ j)| = 1 := by
    cases hσ : σ j <;> norm_num [sign, hσ]
  dsimp [applySign]
  rw [abs_mul, hsign, one_mul]
  exact h

lemma applySign_mem_sphere {m d R : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ sphere m d R) (σ : Sign d) : applySign σ x ∈ sphere m d R := by
  refine Finset.mem_filter.mpr ⟨applySign_mem_box (Finset.mem_filter.mp hx).1 σ, ?_⟩
  rw [energy_applySign]
  exact (Finset.mem_filter.mp hx).2

lemma inner_applySign {d : ℕ} (σ τ : Sign d) (x y : Fin d → ℤ) :
    inner (applySign σ x) (applySign τ y) =
      ∑ j, sign (σ j) * sign (τ j) * (x j * y j) := by
  unfold inner
  apply Finset.sum_congr rfl
  intro j _
  dsimp [applySign]
  ring

lemma inner_sq_applySign {d : ℕ} (σ τ : Sign d) (x y : Fin d → ℤ) :
    (inner (applySign σ x) (applySign τ y)) ^ 2 =
      ∑ i, ∑ j, signTerm σ τ x y i j := by
  rw [pow_two, inner_applySign, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [signTerm]

lemma sum_signTerm {d : ℕ} (x y : Fin d → ℤ) (i j : Fin d) :
    ∑ σ' : Sign d, ∑ τ' : Sign d, signTerm σ' τ' x y i j =
      if i = j then (2 ^ d : ℤ) * (2 ^ d : ℤ) * (x i * y i * (x j * y j)) else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hterm : ∀ σ' τ' : Sign d, signTerm σ' τ' x y i i = (x i * y i) * (x i * y i) := by
      intro σ' τ'
      dsimp [signTerm]
      calc
        _ = (sign (σ' i) ^ 2) * (sign (τ' i) ^ 2) * ((x i * y i) * (x i * y i)) := by ring
        _ = _ := by rw [sign_sq, sign_sq]; ring
    simp_rw [hterm]
    simp
    ring
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro σ' _
    let C : ℤ := sign (σ' i) * sign (σ' j) * (x i * y i * (x j * y j))
    calc
      ∑ τ' : Sign d, signTerm σ' τ' x y i j =
          C * ∑ τ' : Sign d, sign (τ' i) * sign (τ' j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ' _
        dsimp [signTerm, C]
        ring
      _ = 0 := by
        have hzero : ∑ τ' : Sign d, sign (τ' i) * sign (τ' j) = 0 := by
          simpa using sum_sign_pair_eq_zero_of_ne hij (1 : ℤ)
        rw [hzero, mul_zero]

lemma sum_inner_sq_applySign {d : ℕ} (x y : Fin d → ℤ) :
    ∑ σ : Sign d, ∑ τ : Sign d, (inner (applySign σ x) (applySign τ y)) ^ 2 =
      (2 ^ d : ℤ) * (2 ^ d : ℤ) * ∑ j, (x j * y j) ^ 2 := by
  classical
  simp_rw [inner_sq_applySign]
  calc
    _ = ∑ σ : Sign d, ∑ i, ∑ τ : Sign d, ∑ j, signTerm σ τ x y i j := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ σ : Sign d, ∑ τ : Sign d, ∑ j, signTerm σ τ x y i j :=
      Finset.sum_comm
    _ = ∑ i, ∑ σ : Sign d, ∑ j, ∑ τ : Sign d, signTerm σ τ x y i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ σ : Sign d, ∑ τ : Sign d, signTerm σ τ x y i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, if i = j then (2 ^ d : ℤ) * (2 ^ d : ℤ) *
        (x i * y i * (x j * y j)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact sum_signTerm x y i j
    _ = (2 ^ d : ℤ) * (2 ^ d : ℤ) * ∑ j, (x j * y j) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

def signPairs (d : ℕ) : Finset (Sign d × Sign d) := Finset.univ

def badSignPair {d : ℕ} (w : ℕ) (x y : Fin d → ℤ) (p : Sign d × Sign d) : Prop :=
  (w : ℤ) < |2 * inner (applySign p.1 x) (applySign p.2 y)|

def signBad {d : ℕ} (w : ℕ) (x y : Fin d → ℤ) : Finset (Sign d × Sign d) := by
  classical
  exact (signPairs d).filter (badSignPair w x y)

lemma card_signPairs (d : ℕ) : (signPairs d).card = (2 ^ d) * (2 ^ d) := by
  simp [signPairs, Sign]

lemma card_signBad_mul_w_sq_le {d : ℕ} (x y : Fin d → ℤ) (w : ℕ) :
    (signBad w x y).card * (w : ℝ) ^ 2 ≤
      4 * (((2 ^ d : ℤ) * (2 ^ d : ℤ) * ∑ j, (x j * y j) ^ 2 : ℤ) : ℝ) := by
  classical
  let I : Sign d × Sign d → ℤ := fun p ↦
    inner (applySign p.1 x) (applySign p.2 y)
  have hpoint : ∀ p ∈ signPairs d,
      (if badSignPair w x y p then (w : ℝ) ^ 2 else 0) ≤ 4 * (I p : ℝ) ^ 2 := by
    intro p _
    by_cases hb : badSignPair w x y p
    · rw [ite_eq_left hb]
      have hb' : (w : ℤ) < |2 * I p| := hb
      have hprod : 0 ≤ (|2 * I p| - (w : ℤ)) * (|2 * I p| + (w : ℤ)) :=
        mul_nonneg (sub_nonneg.mpr hb'.le) (by positivity)
      have hsquare : |2 * I p| ^ 2 = (2 * I p) ^ 2 := sq_abs _
      have hsqZ : (w : ℤ) ^ 2 ≤ 4 * (I p) ^ 2 := by
        nlinarith
      exact_mod_cast hsqZ
    · rw [ite_eq_right hb]
      positivity
  have hcard : (signBad w x y).card =
      ∑ p ∈ signPairs d, if badSignPair w x y p then 1 else 0 := by
    simp [signBad]
  calc
    ((signBad w x y).card : ℝ) * (w : ℝ) ^ 2 =
        ∑ p ∈ signPairs d, if badSignPair w x y p then (w : ℝ) ^ 2 else 0 := by
      rw [hcard, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hb : badSignPair w x y p <;> simp [hb]
    _ ≤ ∑ p ∈ signPairs d, 4 * (I p : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact hpoint p hp
    _ = 4 * ∑ σ : Sign d, ∑ τ : Sign d, (I (σ, τ) : ℝ) ^ 2 := by
      change (∑ p : Sign d × Sign d, 4 * (I p : ℝ) ^ 2) = _
      rw [Fintype.sum_prod_type]
      simp [Finset.mul_sum]
    _ = 4 * (((2 ^ d : ℤ) * (2 ^ d : ℤ) * ∑ j, (x j * y j) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast congrArg (fun z : ℤ ↦ 4 * z) (sum_inner_sq_applySign x y)

lemma sum_mul_sq_le_of_mem_box {m d : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ box m d) (hy : y ∈ box m d) :
    ∑ j, (x j * y j) ^ 2 ≤ (d : ℤ) * (m : ℤ) ^ 4 := by
  classical
  calc
    _ ≤ ∑ _j : Fin d, (m : ℤ) ^ 4 := by
      apply Finset.sum_le_sum
      intro j _
      have hx' := abs_le_of_mem_box hx j
      have hy' := abs_le_of_mem_box hy j
      have hprod : |x j * y j| ≤ |(m : ℤ) ^ 2| := by
        have hm : |(m : ℤ) ^ 2| = (m : ℤ) ^ 2 := abs_of_nonneg (by positivity)
        rw [abs_mul, hm]
        simpa [pow_two] using mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
      have hsq := (sq_le_sq).mpr hprod
      convert hsq using 1
      all_goals ring
    _ = (d : ℤ) * (m : ℤ) ^ 4 := by simp

lemma card_signBad_mul_w_sq_le_box {m d : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ box m d) (hy : y ∈ box m d) (w : ℕ) :
    (signBad w x y).card * (w : ℝ) ^ 2 ≤
      4 * (2 ^ d : ℝ) * (2 ^ d : ℝ) * (d : ℝ) * (m : ℝ) ^ 4 := by
  have hcoord : ((∑ j, (x j * y j) ^ 2 : ℤ) : ℝ) ≤ (d : ℝ) * (m : ℝ) ^ 4 := by
    exact_mod_cast sum_mul_sq_le_of_mem_box hx hy
  calc
    ((signBad w x y).card : ℝ) * (w : ℝ) ^ 2 ≤
        4 * (((2 ^ d : ℤ) * (2 ^ d : ℤ) * ∑ j, (x j * y j) ^ 2 : ℤ) : ℝ) :=
      card_signBad_mul_w_sq_le x y w
    _ = 4 * (2 ^ d : ℝ) * (2 ^ d : ℝ) * ((∑ j, (x j * y j) ^ 2 : ℤ) : ℝ) := by
      push_cast
      ring
    _ ≤ 4 * (2 ^ d : ℝ) * (2 ^ d : ℝ) * ((d : ℝ) * (m : ℝ) ^ 4) := by
      apply mul_le_mul_of_nonneg_left hcoord
      positivity
    _ = 4 * (2 ^ d : ℝ) * (2 ^ d : ℝ) * (d : ℝ) * (m : ℝ) ^ 4 := by ring

end

end KiwiLean.S0282

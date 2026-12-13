module

public import KiwiLean.P16a.Profile

/-! Logarithmic profiles for the union of two terminal supports. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Profile

private lemma terminal_weight {n : ℕ} {P : Finset ℕ} {u : ℝ} (hn : 2 ≤ n)
    (hp : ∀ z ∈ P, 1 ≤ z) (hprod : (↑(∏ z ∈ P, z) : ℝ) ≤ ((n:ℝ)^u)^2) :
    ∑ z ∈ P, weight n z ≤ 2*u := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hz : ∀ z ∈ P, 0 < (z:ℝ) := fun z h => Nat.cast_pos.mpr (hp z h)
  simp only [weight, div_eq_mul_inv, ← sum_mul, ← Real.log_prod (fun z h => (hz z h).ne')]
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.log_pos hn')]
  rw [Nat.cast_prod] at hprod
  have h := Real.log_le_log (prod_pos hz) hprod
  rw [Real.log_pow, Real.log_rpow (zero_lt_one.trans hn')] at h
  norm_num at h
  linarith only [h]

private lemma pair_weight {n z w : ℕ} {u : ℝ} (hn : 2 ≤ n)
    (hz : 1 ≤ z) (hw : 1 ≤ w) (h : (z:ℝ)*w ≤ (n:ℝ)^u) :
    weight n z + weight n w ≤ u := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hz' : 0 < (z:ℝ) := Nat.cast_pos.mpr hz
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  rw [weight, weight, ← add_div, div_le_iff₀ (Real.log_pos hn'),
    ← Real.log_mul hz'.ne' hw'.ne']
  exact (Real.le_rpow_iff_log_le (mul_pos hz' hw') (zero_lt_one.trans hn')).mp h

/-- Among the three entries x, y, pⱼ the two smallest are y, pⱼ.
When the tail position is a dummy, the bound follows from θ ≤ 1/2. -/
private lemma terminal_pair {n J : ℕ} {P : Finset ℕ} {b θ η : ℝ}
    (hn : 2 ≤ n) (hη : 0 < η) (hθ : θ ≤ 1/2)
    (hpair : ∀ z ∈ P, ∀ w ∈ P, ∀ p ∈ P, z ≠ w → z ≠ p → w ≠ p →
      (z:ℝ)*w ≤ (n:ℝ)^(1-θ+η) ∨ (z:ℝ)*p ≤ (n:ℝ)^(1-θ+η) ∨ (w:ℝ)*p ≤ (n:ℝ)^(1-θ+η))
    {x y : ℕ} {p : Fin J → ℕ} (h : Pieces n b (θ-η) P x y p) (j : Fin J) :
    weight n y + weight n (p j) ≤ 1-θ+η := by
  rcases h.distinct j with he | ⟨hx,hy,hp,hxy,hxp,hyp⟩
  · rw [he, weight_one]
    linarith only [h.y_le, h.x_le, hθ, hη]
  rcases hpair x hx y hy (p j) hp hxy hxp hyp with h₁ | h₂ | h₃
  · exact (add_le_add h.y_le (h.p_le j)).trans (pair_weight hn h.x_pos h.y_pos h₁)
  · exact (add_le_add_left h.y_le _).trans (pair_weight hn h.x_pos (h.p_pos j) h₂)
  · exact pair_weight hn h.y_pos (h.p_pos j) h₃

/-- For terminal pairs, the representative retains both the product
bound and the additional restriction on its second and later entries. -/
theorem exists_profile_terminal {ι : Type} {E : Finset ι} {P : ι → Finset ℕ}
    {n : ℕ} {b θ η δ : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hη : 0 < η)
    (hηθ : η ≤ θ) (hθ : θ ≤ 1/2) (hδ : 0 < δ)
    (hp : ∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-η))
    (hprod : ∀ i ∈ E, (↑(∏ z ∈ P i, z) : ℝ) ≤ ((n:ℝ)^(1-θ+η))^2)
    (hpair : ∀ i ∈ E, ∀ z ∈ P i, ∀ w ∈ P i, ∀ p ∈ P i, z ≠ w → z ≠ p → w ≠ p →
      (z:ℝ)*w ≤ (n:ℝ)^(1-θ+η) ∨ (z:ℝ)*p ≤ (n:ℝ)^(1-θ+η) ∨ (w:ℝ)*p ≤ (n:ℝ)^(1-θ+η)) :
    let J := ⌈2/b⌉₊
    ∃ (A : Finset ι) (x y : ι → ℕ) (p : ι → Fin J → ℕ) (α β : ℝ) (a : Fin J → ℝ),
      A ⊆ E ∧ E.card ≤ (⌈1/δ⌉₊+2)^(J+2)*A.card ∧
      0 ≤ β ∧ β ≤ α ∧ α ≤ θ-η ∧ (∀ j, 0 ≤ a j ∧ a j ≤ β) ∧
      α+β+∑ j, a j ≤ 2*(1-θ+η) ∧ (∀ j, β+a j ≤ 1-θ+η) ∧
      (∀ i ∈ A, 1 ≤ x i ∧ (x i:ℝ) ≤ (n:ℝ)^(α+δ)) ∧
      (∀ i ∈ A, 1 ≤ y i ∧ (y i:ℝ) ≤ (n:ℝ)^(β+δ)) ∧
      (∀ i ∈ A, ∀ j, 1 ≤ p i j ∧ (p i j:ℝ) ≤ (n:ℝ)^(a j+δ)) ∧
      ∀ i ∈ A, P i ⊆ {x i,y i} ∪ Icc 1 ⌊(n:ℝ)^b⌋₊ ∪ univ.image (p i) := by
  have hw (i) (hi : i ∈ E) : ∑ z ∈ P i, weight n z ≤ 2*(1-θ+η) :=
    terminal_weight hn (fun z hz => (hp i hi z hz).1) (hprod i hi)
  have hw' (i) (hi : i ∈ E) : ∑ z ∈ P i, weight n z ≤ 2 :=
    (hw i hi).trans (by linarith)
  have h := Profile.select hn hb hη hηθ (by linarith) hδ hp hw'
    (fun α β a => α+β+∑ j, a j ≤ 2*(1-θ+η) ∧ ∀ j, β+a j ≤ 1-θ+η)
    (by simp; constructor <;> intros <;> linarith)
    (fun i hi _ _ _ h => ⟨h.total.trans (hw i hi), terminal_pair hn hη hθ (hpair i hi) h⟩)
  simpa only [and_assoc] using h

end KiwiLean.P16a

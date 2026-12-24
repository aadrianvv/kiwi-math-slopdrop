import KiwiLean.P6c.GlobalEndpoint

/-! Natural witnesses for the endpoint comparison and the uniform degree box. -/
namespace KiwiLean.P6c.Global
open Finset
noncomputable section

variable {r N m : ℕ}

def shortage (r N m : ℕ) : ℝ := (r : ℝ) - (m : ℝ) / N

def deficit (N : ℕ) (d : Fin r → ℕ) (i : Fin r) : ℝ :=
  1 - (d i : ℝ) / N

theorem deficit_sum (N : ℕ) (d : Fin r → ℕ) :
    ∑ i, deficit N d i = shortage r N (∑ i, d i) := by
  simp only [deficit, shortage, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← sum_div, Nat.cast_sum]

theorem deficit_valid (hN : 0 < N) {d : Fin r → ℕ}
    (hd : Antitone d) (hb : ∀ i, d i ≤ N) (hs : ∑ i, d i = m) :
    (∀ i, 0 ≤ deficit N d i) ∧ Monotone (deficit N d) ∧
      ∑ i, deficit N d i = shortage r N m := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_, by rw [deficit_sum, hs]⟩
  · intro i
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast hb i
  · intro i j hij
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd hij) hn.le

private theorem below_cap (hN : 0 < N) (hD : 0 < shortage r N m) : m < r * N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have H := (div_lt_iff₀ hn).mp (sub_pos.mp hD)
  exact_mod_cast H

def concentrated (N m : ℕ) (k i : Fin r) : ℕ :=
  if k ≤ i then m - k.val * N else N

theorem concentrated_witness (hN : 0 < N) (hD : 0 < shortage r N m)
    (hD' : shortage r N m < 1) (k : Fin r) (hk : tailSize k = 1) :
    Antitone (concentrated N m k) ∧ (∀ i, concentrated N m k i ≤ N) ∧
      (∑ i, concentrated N m k i) = m ∧
      deficit N (concentrated N m k) = vertex (shortage r N m) k := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : r = k.val + 1 := by unfold tailSize at hk; omega
  have hr' : (r : ℝ) = k.val + 1 := by exact_mod_cast hr
  have hlow : k.val * N ≤ m := by
    have h : (k.val : ℝ) < (m : ℝ) / N := by unfold shortage at hD'; linarith
    have g : k.val * N < m := by exact_mod_cast (lt_div_iff₀ hn).mp h
    exact g.le
  have hu : m - k.val * N ≤ N := by
    have H := below_cap hN hD
    rw [hr, add_mul, one_mul] at H
    omega
  have he : deficit N (concentrated N m k) = vertex (shortage r N m) k := by
    funext i
    simp only [deficit, concentrated, vertex, good, decide_eq_true_eq]
    split
    · rw [Nat.cast_sub hlow, Nat.cast_mul, hk, Nat.cast_one, div_one, shortage, hr']
      field_simp
      ring
    · rw [div_self hn.ne', sub_self]
  refine ⟨?_, ?_, ?_, he⟩
  · intro i j hij
    unfold concentrated
    split_ifs <;> omega
  · intro i
    unfold concentrated
    split <;> omega
  · have H := deficit_sum N (concentrated N m k)
    rw [he, vertex_sum] at H
    unfold shortage at H
    have H' : ((∑ i, concentrated N m k i : ℕ) : ℝ) / N = (m : ℝ) / N := by
      linarith
    field_simp at H'
    exact_mod_cast H'

def rounded (r m : ℕ) (i : Fin r) : ℕ :=
  m / r + if i.val < m % r then 1 else 0

theorem rounded_witness (hr : 0 < r) (hm : m < r * N) :
    Antitone (rounded r m) ∧ (∀ i, rounded r m i ≤ N) ∧
      (∑ i, rounded r m i) = m ∧
      ∀ i, |(rounded r m i : ℝ) - (m : ℝ) / r| ≤ 1 := by
  have hq : m / r < N := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [mul_comm])
  have ht := Nat.mod_lt m hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    unfold rounded
    split_ifs <;> omega
  · intro i
    unfold rounded
    split <;> omega
  · have hf : univ.filter (fun i : Fin r ↦ i.val < m % r) = Iio (⟨m % r, ht⟩ : Fin r) := by
      ext i
      simp [Fin.lt_def]
    unfold rounded
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_filter, hf,
      sum_const, Fin.card_Iio]
    simp [Nat.div_add_mod]
  · intro i
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have ht' : ((m % r : ℕ) : ℝ) < r := by exact_mod_cast ht
    have he : (r : ℝ) * ((m / r : ℕ) : ℝ) + ((m % r : ℕ) : ℝ) = m := by
      exact_mod_cast Nat.div_add_mod m r
    have hlo : ((m / r : ℕ) : ℝ) ≤ (m : ℝ) / r := by
      rw [le_div_iff₀ hr']
      linarith [show (0 : ℝ) ≤ ((m % r : ℕ) : ℝ) by positivity]
    have hhi : (m : ℝ) / r < ((m / r : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hr']
      linarith
    unfold rounded
    split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- Sorted optimality is enough: the two comparisons used here are themselves sorted. -/
def Optimal (p : Equiv.Perm (Fin r) → Fin r → Fin r) (N m : ℕ) (d : Fin r → ℕ) : Prop :=
  ∀ e : Fin r → ℕ, Antitone e → (∀ i, e i ≤ N) → (∑ i, e i) = m →
    score p N (deficit N e) ≤ score p N (deficit N d)

theorem concentrated_optimum (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {g : ℝ} (hN : 0 < N) (hD : 0 < shortage r N m) (hD' : shortage r N m < 1)
    (hg : 0 < g) {d : Fin r → ℕ} (hd : Antitone d) (hb : ∀ i, d i ≤ N)
    (hs : ∑ i, d i = m) (opt : Optimal p N m d)
    (k : Fin r) (hk : tailSize k = 1)
    (gap : ∀ j, j ≠ k → score p N (vertex (shortage r N m) j) + g ≤
      score p N (vertex (shortage r N m) k)) : d = concentrated N m k := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hx, hmon, hsum⟩ := deficit_valid hN hd hb hs
  obtain ⟨he, he', he'', hev⟩ := concentrated_witness hN hD hD' k hk
  have hbest := opt _ he he' he''
  rw [hev] at hbest
  have H := winning_vertex_unique p hn hD hD' hg hx hmon hsum k gap hbest
  funext i
  have hi := congrFun (H.trans hev.symm) i
  unfold deficit at hi
  have eq : (d i : ℝ) / N = (concentrated N m k i : ℝ) / N := by linarith
  field_simp at eq
  exact_mod_cast eq

/-- The caller supplies the O(1/N) score error of the explicitly rounded witness.
The output bound C/g has no dependence on N. -/
theorem balanced_box (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {C g : ℝ} (hN : 0 < N) (hD : 0 < shortage r N m) (hD' : shortage r N m < 1)
    (hg : 0 < g) {d : Fin r → ℕ} (hd : Antitone d) (hb : ∀ i, d i ≤ N)
    (hs : ∑ i, d i = m) (opt : Optimal p N m d)
    (k : Fin r) (hk : k.val = 0)
    (gap : ∀ j, j ≠ k → score p N (vertex (shortage r N m) j) + g ≤
      score p N (vertex (shortage r N m) k))
    (roundErr : score p N (vertex (shortage r N m) k) ≤
      score p N (deficit N (rounded r m)) + C / N) :
    ∀ i, |(d i : ℝ) - (m : ℝ) / r| ≤ C / g := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 < r := by omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨hx, hmon, hsum⟩ := deficit_valid hN hd hb hs
  obtain ⟨he, he', he'', _⟩ := rounded_witness hr (below_cap hN hD)
  have hbest := opt _ he he' he''
  have near := roundErr.trans (add_le_add hbest (le_refl _))
  have H := (localize p hn hD hD' hg hx hmon hsum k gap near).2
  intro i
  calc
    _ = (N : ℝ) * |deficit N d i - vertex (shortage r N m) k i| := by
      have hgk : good k i = true := by simp [good, Fin.le_def, hk]
      have ee : (d i : ℝ) - (m : ℝ) / r =
          -(N : ℝ) * (deficit N d i - vertex (shortage r N m) k i) := by
        simp only [deficit, vertex, ite_eq_left hgk, tailSize, hk, Nat.sub_zero, shortage]
        field_simp
        ring
      rw [ee, abs_mul, abs_neg, abs_of_pos hn]
    _ ≤ (N : ℝ) * ((C / g) / N) := mul_le_mul_of_nonneg_left (H i) hn.le
    _ = C / g := by field_simp

#print axioms concentrated_optimum
#print axioms balanced_box
end
end KiwiLean.P6c.Global

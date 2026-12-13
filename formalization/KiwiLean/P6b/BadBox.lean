import KiwiLean.P6b.RecordEntropy

/-! P6b §1: if a large prescribed subset has few high labels then,
outside a second short mask, all its sides can be truncated. Either
the original level was already far from its target or truncation
has a fixed exponential cost. -/
namespace KiwiLean.P6b.Box
open Finset KiwiLean.P6a Real
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]

def trim (c : V → I) (p : Code V I) (A R : Finset V) (h : ℝ) (x : V) : ℝ :=
  if x ∈ A \ R then min h (side c p x) else side c p x

theorem trim_nonneg (c : V → I) (p : Code V I) (A R : Finset V) {h : ℝ}
    (hh : 0 ≤ h) (x : V) : 0 ≤ trim c p A R h x := by
  unfold trim
  split
  · exact le_min hh (side_nonneg _ _ _)
  · exact side_nonneg _ _ _

theorem trim_le (c : V → I) (p : Code V I) (A R : Finset V) (h : ℝ) (x : V) :
    trim c p A R h x ≤ side c p x := by
  unfold trim
  split
  · exact min_le_right _ _
  · exact le_rfl

variable [Nonempty V]

/-- Every unmasked low vertex shortens its side by at least the factor
exp(-d) whenever the part level is ≥ h+d. The first mask causes no loss:
its original side is one, so it too can be shortened. -/
theorem trim_gain (c : V → I) (p : Code V I) (A R : Finset V) {h d : ℝ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) {i : I} (hA : ∀ x ∈ A, c x = i)
    (hz : h+d ≤ level V p.1 i) :
    (∏ x, trim c p A R h x) ≤ exp (((A \ R).card:ℝ) * (-d)) * ∏ x, side c p x := by
  let w (x : V) := if x ∈ A \ R then exp (-d) else 1
  have hw : (∏ x, w x) = exp (((A \ R).card:ℝ) * (-d)) := by
    calc
      _ = ∏ x ∈ A \ R, w x := (prod_subset (subset_univ _) (fun _ _ hx ↦ ite_eq_right hx)).symm
      _ = ∏ _x ∈ A \ R, exp (-d) := prod_congr rfl fun _ hx ↦ ite_eq_left hx
      _ = _ := by rw [prod_const,Real.exp_nat_mul]
  rw [← hw,← prod_mul_distrib]
  apply prod_le_prod₀ (fun x _ ↦ trim_nonneg c p A R hh x)
  intro x _
  by_cases hx : x ∈ A \ R
  · have hs : h + d ≤ side c p x := by
      unfold side
      split
      · exact hz.trans (level_le_one p.1 i)
      · rwa [hA x (mem_sdiff.mp hx).1]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) (side_nonneg c p x)
    have hmul := mul_le_of_le_one_right hd (side_le_one c p x)
    simp only [trim,w,ite_eq_left hx]
    exact (min_le_left _ _).trans (by linarith only [hs,he,hmul])
  · simp only [trim,w,ite_eq_right hx,one_mul]
    exact le_rfl

variable [Fintype I] [DecidableEq I]

def gain (ε η : ℝ) := min (ε^2/64) (η*ε/4)

theorem gain_pos {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : 0 < gain ε η := by
  unfold gain
  exact lt_min (by positivity) (by positivity)

theorem bad_box (c : V → I) {L : ℕ} {p : Code V I}
    (hp : p ∈ thresholdRecords V I L)
    {v : I → ℝ} (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {γ τ : ℝ} (ht : τ ≤ 1/2) (hγ : ∀ i, 2 * γ ≤ τ * v i)
    (hc : ∀ i, v i - γ ≤ partMass c i)
    (hL : (L:ℝ) ≤ γ * Fintype.card V) (hk : (Fintype.card I:ℝ) ≤ τ * Fintype.card V)
    {i : I} {ε η : ℝ} (hε : 0 < ε) (hε' : ε ≤ v i)
    {A R : Finset V} (hA : ∀ x ∈ A, c x = i) (hA' : η * Fintype.card V ≤ (A.card:ℝ))
    (hR : (R.card:ℝ) ≤ η * Fintype.card V / 2) :
    (∏ x, trim c p A R (v i-ε) x) ≤ exp ((Fintype.card V:ℝ) *
      ((∑ j, v j * log (v j)) + τ * (2 - ∑ j, v j * log (v j)) - gain ε η)) := by
  have hb := record_volume c hp hv hs ht hγ hc hL hk
  let D := ∑ j, (level V p.1 j - v j)^2
  have hd : 0 ≤ D := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hn : 0 ≤ (Fintype.card V:ℝ) := Nat.cast_nonneg _
  by_cases hz : v i - ε + ε/2 ≤ level V p.1 i
  · have h := trim_gain c p A R (sub_nonneg.mpr hε') (half_pos hε).le hA hz
    refine h.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    have hc' : (A.card:ℝ) ≤ ((A \ R).card:ℝ) + R.card := by
      exact_mod_cast (show A.card ≤ (A \ R).card + R.card from card_le_card_sdiff_add_card)
    have hleft : η * Fintype.card V / 2 ≤ ((A \ R).card:ℝ) := by linarith
    have hg : gain ε η ≤ η*ε/4 := min_le_right _ _
    dsimp only [D] at hd
    linarith only [mul_le_mul_of_nonneg_right hleft hε.le,
      mul_le_mul_of_nonneg_left hg hn,mul_nonneg hn hd]
  · have ht' : (∏ x, trim c p A R (v i-ε) x) ≤ ∏ x, side c p x :=
      prod_le_prod₀ (fun x _ ↦ trim_nonneg c p A R (sub_nonneg.mpr hε') x)
        (fun x _ ↦ trim_le c p A R (v i-ε) x)
    refine ht'.trans (hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hn)))
    have hsq := pow_le_pow_left₀ (half_pos hε).le
      (show ε/2 ≤ v i - level V p.1 i by linarith) 2
    rw [sub_sq_comm] at hsq
    have hdiag := single_le_sum (f := fun j ↦ (level V p.1 j - v j)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    have hg : gain ε η ≤ ε^2/64 := min_le_left _ _
    linarith only [hg,hsq,hdiag]

#print axioms trim_gain
#print axioms bad_box
end
end KiwiLean.P6b.Box

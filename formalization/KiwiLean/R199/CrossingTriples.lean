import KiwiLean.R199.CrossingPairs

/-!
# Charging triple corrections

For X ≤ y^(1+a), an admissible triple either contains a prime of
size at most y^(1−a), or has two primes at most y^a. We retain
the pair constraint in the first case.
-/

namespace KiwiLean.R199.Crossing

open Finset
noncomputable section

private def wt (x : ℝ) (p : ℕ) := if (p:ℝ) ≤ x then (p:ℝ)⁻¹ else 0

private def charge (y X : ℝ) (p q r : ℕ) :=
  wt (scale y (1-a)) p * ((q:ℝ)⁻¹ * wt (X/q) r) +
    (p:ℝ)⁻¹ * (wt (scale y a) q * wt (scale y a) r)

private theorem nn (x : ℝ) (p : ℕ) : 0 ≤ wt x p := by unfold wt; split <;> positivity

private theorem nonneg (y X : ℝ) (p q r : ℕ) : 0 ≤ charge y X p q r :=
  add_nonneg (mul_nonneg (nn _ _) (mul_nonneg (by positivity) (nn _ _)))
    (mul_nonneg (by positivity) (mul_nonneg (nn _ _) (nn _ _)))

private theorem split_cases {p q r : ℕ} {y X : ℝ} (pos : 0 < (p:ℝ))
    (small : X ≤ scale y b) (prod : (p:ℝ)*(q*r) ≤ X) :
    (p:ℝ) ≤ scale y (1-a) ∨ (q:ℝ) ≤ scale y a ∨ (r:ℝ) ≤ scale y a := by
  by_contra! h
  have large := mul_lt_mul_of_pos_right h.1
    (mul_pos (scale_pos y a) (scale_pos y a))
  have qr := mul_lt_mul h.2.1 h.2.2.le (scale_pos y a) ((scale_pos y a).trans h.2.1).le
  have strict := large.trans (mul_lt_mul_of_pos_left qr pos)
  rw [← scale_add, ← scale_add, show 1-a+(a+a) = b by unfold b; ring] at strict
  exact strict.not_ge (prod.trans small)

private theorem pay {p q r : ℕ} {y X : ℝ} (pp : 1 ≤ (p:ℝ)) (qp : 0 < (q:ℝ))
    (rp : 0 < (r:ℝ)) (prod : (p:ℝ)*(q*r) ≤ X)
    (h : (p:ℝ) ≤ scale y (1-a) ∨ ((q:ℝ) ≤ scale y a ∧ (r:ℝ) ≤ scale y a)) :
    (p:ℝ)⁻¹ * ((q:ℝ)⁻¹ * (r:ℝ)⁻¹) ≤ charge y X p q r := by
  unfold charge
  rcases h with low|both
  · have le : (r:ℝ) ≤ X/q := (le_div_iff₀ qp).mpr (by
      rw [mul_comm]
      exact (le_mul_of_one_le_left (by positivity) pp).trans prod)
    have h₁ : wt (scale y (1-a)) p = (p:ℝ)⁻¹ := ite_eq_left low
    have h₂ : wt (X/q) r = (r:ℝ)⁻¹ := ite_eq_left le
    rw [h₁,h₂]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (nn _ _) (nn _ _)))
  · have h₁ : wt (scale y a) q = (q:ℝ)⁻¹ := ite_eq_left both.1
    have h₂ : wt (scale y a) r = (r:ℝ)⁻¹ := ite_eq_left both.2
    rw [h₁,h₂]
    exact le_add_of_nonneg_left (mul_nonneg (nn _ _) (mul_nonneg (by positivity) (nn _ _)))

private theorem cyclic {p q r : ℕ} {y X : ℝ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (small : X ≤ scale y b) :
    (p:ℝ)⁻¹ * ((q:ℝ)⁻¹ * wt (X/p/q) r) ≤
      charge y X p q r + charge y X q r p + charge y X r p q := by
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have qo : 1 ≤ (q:ℝ) := by exact_mod_cast hq.one_le
  have ro : 1 ≤ (r:ℝ) := by exact_mod_cast hr.one_le
  have pp := zero_lt_one.trans_le po
  have qp := zero_lt_one.trans_le qo
  have rp := zero_lt_one.trans_le ro
  unfold wt
  split
  · rename_i h
    have prod : (p:ℝ)*(q*r) ≤ X := by
      have hh := (le_div_iff₀ pp).mp ((le_div_iff₀ qp).mp h)
      linarith
    have prod' : (q:ℝ)*(r*p) ≤ X := by linarith
    have prod'' : (r:ℝ)*(p*q) ≤ X := by linarith
    have one := split_cases pp small prod
    have two := split_cases qp small prod'
    have three := split_cases rp small prod''
    have alt :
        ((p:ℝ) ≤ scale y (1-a) ∨ ((q:ℝ) ≤ scale y a ∧ (r:ℝ) ≤ scale y a)) ∨
        ((q:ℝ) ≤ scale y (1-a) ∨ ((r:ℝ) ≤ scale y a ∧ (p:ℝ) ≤ scale y a)) ∨
        ((r:ℝ) ≤ scale y (1-a) ∨ ((p:ℝ) ≤ scale y a ∧ (q:ℝ) ≤ scale y a)) := by tauto
    rcases alt with c|c|c
    · linarith only [pay po qp rp prod c, nonneg y X q r p, nonneg y X r p q]
    · linarith only [pay qo rp pp prod' c, nonneg y X p q r, nonneg y X r p q]
    · linarith only [pay ro pp qp prod'' c, nonneg y X p q r, nonneg y X q r p]
  · rw [mul_zero,mul_zero]
    exact add_nonneg (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _)) (nonneg _ _ _ _ _)

private theorem wt_sum (P : Finset ℕ) (X : ℝ) :
    (∑ p ∈ P, wt X p) = mass (initial P X) := by rw [initial,mass,sum_filter]; rfl

private theorem charges (P : Finset ℕ) (y X : ℝ) :
    8 * (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, charge y X p q r) =
      lam P y * I₂ P X + (tau P y)^2 * (2*mass P) := by
  simp only [charge,sum_add_distrib,← mul_sum,wt_sum]
  simp only [← sum_mul]
  simp only [wt_sum]
  unfold lam tau I₁ I₂
  unfold mass
  ring

private theorem rotate (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, f q r p) = ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, f p q r := by
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]

theorem I₃_cap {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {y X : ℝ}
    (small : X ≤ scale y b) :
    I₃ P X ≤ 3*lam P y * I₂ P X + 3*(tau P y)^2 * (2*mass P) := by
  have bound := sum_le_sum (s := P) fun p hp => sum_le_sum (s := P) fun q hq =>
    sum_le_sum (s := P) fun r hr => cyclic (pr p hp) (pr q hq) (pr r hr) small
  simp only [sum_add_distrib] at bound
  rw [rotate P (fun p q r => charge y X q r p),rotate P (charge y X)] at bound
  have exactSum : I₃ P X =
      8 * ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, (p:ℝ)⁻¹ * ((q:ℝ)⁻¹ * wt (X/p/q) r) := by
    simp only [← mul_sum,wt_sum,I₃,I₂]
    rw [show (8:ℝ) = 2*4 by norm_num,mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  linarith only [bound, exactSum, charges P y X]

end
end KiwiLean.R199.Crossing

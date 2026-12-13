import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Approximate positive scaling eigenvectors without a compact-operator
Perron theorem. We do not assume convergence or divergence at the
abscissa itself. The mass of a single rescaled profile is a n; the
weighted prefix sum is the normalizing constant. -/
namespace KiwiLean.P5e.Cone.Mellin
open Finset Set
noncomputable section

def mass (a : ℕ → ℝ) (s : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, a i / s^i

def good (a : ℕ → ℝ) := {s : ℝ | 0 < s ∧ ∃ M : ℝ, ∀ n : ℕ, mass a s n ≤ M}

theorem mass_step (a : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    mass a s (n+1) = mass a s n + a n/s^n := by
  unfold mass
  rw [sum_range_succ]

variable {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
include ha

theorem mass_mono {s : ℝ} (hs : 0 < s) : Monotone (mass a s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mass_step]
  exact le_add_of_nonneg_right (div_nonneg (ha _) (by positivity))

theorem mass_compare {s t : ℝ} (hs : 0 < s) (ht : s < t) (n : ℕ) :
    mass a s n ≤ (t/s)^n * mass a t n := by
  have ht' := hs.trans ht
  have hr := (one_lt_div hs).mpr ht
  rw [mass,mass,mul_sum]
  refine sum_le_sum (fun i hi ↦ ?_)
  calc
    _ = (t/s)^i * (a i/t^i) := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hr.le (mem_range.mp hi).le) (div_nonneg (ha i) (by positivity))

/-- If the weights have bounded partial sums at t but unbounded sums
at s, a normalized cutoff exists whose terminal mass is negligible. -/
theorem cutoff {s t ε : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ∈ good a)
    (hu : s ∉ good a) (he : 0 < ε) (hr : t < s*(1+ε))
    {K : ℝ} (hk : 0 < K) :
    ∃ n : ℕ, K < mass a s n ∧ a n/s^n ≤ ε * mass a s n := by
  obtain ⟨M,hm⟩ := ht.2
  obtain ⟨j,hj⟩ : ∃ j, K < mass a s j := by
    by_contra! h
    exact hu ⟨hs,K,h⟩
  have hj' := hk.trans hj
  by_contra! hn
  have hl (k : ℕ) : (1+ε)^k * mass a s j ≤ mass a s (j+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hn (j+k) (hj.trans_le (mass_mono ha hs (Nat.le_add_right j k)))
      rw [← Nat.add_assoc,mass_step,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (by linarith only [hh])
  let b := t/s
  have hb : 0 < b := div_pos (hs.trans hst) hs
  have hb' : b < 1+ε := (div_lt_iff₀ hs).mpr (by rw [mul_comm]; exact hr)
  obtain ⟨k,hk'⟩ := pow_unbounded_of_one_lt (b^j*M / mass a s j)
    ((one_lt_div hb).mpr hb')
  rw [div_pow (1+ε) b k,div_lt_div_iff₀ hj' (by positivity)] at hk'
  have hh := (hl k).trans ((mass_compare ha hs hst (j+k)).trans
    (mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hb.le _)))
  change _ ≤ b^(j+k)*M at hh
  rw [pow_add] at hh
  linarith only [hk',hh]

theorem critical_lower {q c : ℝ} (hc : 0 < c)
    (hl : ∀ n : ℕ, c*q^n ≤ a n) : q ∈ lowerBounds (good a) := by
  intro s hs
  obtain ⟨hs,M,hm⟩ := hs
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M/c) ((one_lt_div hs).mpr h)
  have he : a n/s^n ≤ M := by
    have hu := hm (n+1)
    rw [mass_step] at hu
    have hx : 0 ≤ mass a s n := by
      exact sum_nonneg (fun i _ ↦ div_nonneg (ha _) (by positivity))
    linarith only [hx,hu]
  rw [div_pow,div_lt_div_iff₀ hc (by positivity)] at hn
  linarith only [hn,(div_le_iff₀ (by positivity)).mp he,hl n]

omit ha in
theorem critical_upper {C : ℝ} (hc : 0 ≤ C) (hu : ∀ n, a n ≤ C) :
    (2:ℝ) ∈ good a := by
  have h (n : ℕ) : mass a 2 n + 2*C/2^n ≤ 2*C := by
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      rw [mass_step,pow_succ,show 2*C/(2^n*2) = C/(2:ℝ)^n by field_simp]
      rw [mul_div_assoc] at ih
      linarith only [ih,div_le_div_of_nonneg_right (hu n) (by positivity : 0 ≤ (2:ℝ)^n)]
  exact ⟨by norm_num,2*C,fun n ↦ (le_add_of_nonneg_right
    (by positivity : 0 ≤ 2*C/(2:ℝ)^n)).trans (h n)⟩

/-- A fixed positive ratio r works with arbitrarily small errors on
both ends of finite weighted sums. -/
theorem approximate_ratio {q c C : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hl : ∀ n : ℕ, c*q^n ≤ a n) (hu : ∀ n, a n ≤ C) :
    ∃ r : ℝ, q ≤ r ∧ r ≤ 2 ∧ ∀ ε > 0, ∀ K > (0:ℝ),
      ∃ s > 0, s < r ∧ r < s*(1+ε) ∧
        ∃ n : ℕ, K < mass a s n ∧ a n/s^n ≤ ε * mass a s n := by
  have h₂ := critical_upper ((ha 0).trans (hu 0)) hu
  have hn : (good a).Nonempty := ⟨_,h₂⟩
  have hb := critical_lower ha hc hl
  have hB : BddBelow (good a) := ⟨q,hb⟩
  let r := sInf (good a)
  have hq' : q ≤ r := le_csInf hn hb
  have hr := hq.trans_le hq'
  refine ⟨r,hq',csInf_le hB h₂,fun ε he K hk ↦ ?_⟩
  have hp : 0 < 1+ε := by positivity
  obtain ⟨s,hs,hs'⟩ := exists_between
    (show r/(1+ε) < r from div_lt_self hr (by linarith))
  have hs₀ : 0 < s := lt_trans (by positivity) hs
  have hs₁ := (div_lt_iff₀ hp).mp hs
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt hn hs₁
  exact ⟨s,hs₀,hs',hs₁,cutoff ha hs₀ (hs'.trans_le (csInf_le hB ht)) ht
    (fun h ↦ hs'.not_ge (csInf_le hB h)) he ht' hk⟩

#print axioms approximate_ratio
end
end KiwiLean.P5e.Cone.Mellin

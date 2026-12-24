import KiwiLean.R552.Bessel
import KiwiLean.R552.Imbalance

/-!
# Rigidity of the fixed-block limiting profiles

Use the variable `z=q*t²`, so that the balanced series is
`I₀(2t)^q` and the target coefficient is indexed by `t^(2s)`.
The amplitudes here include the product of the imbalance factorials.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Nat Topology
namespace KiwiLean.R552.Profile

/-- Nonnegative defect data after the exceptional incidences are exposed. -/
structure Shape (ι : Type*) [Fintype ι] where
  free : ℕ
  gap : ι → ℕ
  shift : ℕ
  balance : free + ∑ i, gap i = 2 * shift

variable {ι α : Type*} [Fintype ι] [Fintype α]

def mixture (u : α → Shape ι) (w : α → ℝ) (t : ℝ) : ℝ :=
  ∑ a, w a * t ^ (u a).free * ∏ i, bessel ((u a).gap i) t

lemma Shape.zero_shift {u : Shape ι} (h : u.shift = 0) : u.free = 0 ∧ u.gap = 0 := by
  have he := u.balance
  rw [h] at he
  refine ⟨by omega, funext fun i => ?_⟩
  have hi := single_le_sum (s := univ) (f := u.gap) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact show u.gap i = 0 by omega

variable {u : α → Shape ι} {w : α → ℝ}

/-- The evaluated inequality gives a budget for *every* constant factor
on free vertices, by comparing at arbitrarily large arguments. -/
theorem amplitude_bound (hw : ∀ a, 0 ≤ w a)
    (he : ∀ t, 0 < t → mixture u w t ≤ bessel 0 t ^ Fintype.card ι)
    {C : ℝ} (hC : 0 ≤ C) : ∑ a, w a * C ^ (u a).free ≤ 1 := by
  have ht (a : α) : Tendsto (fun t => ∏ i, bessel ((u a).gap i) t / bessel 0 t) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (a := fun _ : ι => (1 : ℝ))
      (f := fun i t => bessel ((u a).gap i) t / bessel 0 t) univ
      (fun i _ => bessel_ratio ((u a).gap i))
  have hlim : Tendsto (fun t => ∑ a, w a * C ^ (u a).free *
      ∏ i, bessel ((u a).gap i) t / bessel 0 t)
      atTop (𝓝 (∑ a, w a * C ^ (u a).free)) := by
    apply tendsto_finsetSum
    intro a _
    simpa using (ht a).const_mul (w a * C ^ (u a).free)
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop C] with t htC
  have ht0 := hC.trans_lt htC
  simp only [prod_div_distrib, prod_const, card_univ, ← mul_div_assoc, ← sum_div]
  apply (div_le_one (pow_pos (bessel_pos ht0 0) _)).mpr
  refine le_trans (sum_le_sum ?_) (he t ht0)
  intro a _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC htC.le _) (hw a))
    (prod_nonneg fun _ _ => (bessel_pos ht0 _).le)

lemma free_vanishes (hw : ∀ a, 0 ≤ w a)
    (he : ∀ t, 0 < t → mixture u w t ≤ bessel 0 t ^ Fintype.card ι)
    {a : α} (ha : 0 < w a) : (u a).free = 0 := by
  by_contra hf
  let C := (w a)⁻¹ + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (inv_nonneg.mpr ha.le)
  have hc : 0 ≤ C := zero_le_one.trans hC
  have h := amplitude_bound hw he hc
  have h1 : w a * C ^ (u a).free ≤ 1 :=
    (single_le_sum (s := univ) (f := fun i => w i * C ^ (u i).free)
      (fun i _ => mul_nonneg (hw i) (pow_nonneg hc _)) (mem_univ a)).trans h
  have h2 : C ≤ C ^ (u a).free := by
    simpa using pow_le_pow_right₀ hC (show 1 ≤ (u a).free by omega)
  have h3 := (mul_le_mul_of_nonneg_left h2 ha.le).trans h1
  rw [show C = (w a)⁻¹ + 1 from rfl, mul_add, mul_inv_cancel₀ ha.ne',mul_one] at h3
  linarith

variable [DecidableEq ι] [Nonempty ι]

theorem rigidity (hw : ∀ a, 0 ≤ w a)
    (he : ∀ t, 0 < t → mixture u w t ≤ bessel 0 t ^ Fintype.card ι)
    {s : ℕ} (hs : ∀ a, (u a).shift ≤ s)
    (hv : mass (0 : ι → ℕ) s ≤ ∑ a, w a * mass (u a).gap (s - (u a).shift)) :
    (∑ a, w a) = 1 ∧ ∀ a, 0 < w a → (u a).shift = 0 := by
  have h1 : (∑ a, w a) ≤ 1 := by simpa using amplitude_bound hw he (C := 1) zero_le_one
  have hp := mass_pos (0 : ι → ℕ) s
  have hlt (a) (ha : 0 < w a) (hn : (u a).shift ≠ 0) :
      w a * mass (u a).gap (s - (u a).shift) < w a * mass (0 : ι → ℕ) s := by
    have h := (u a).balance
    rw [free_vanishes hw he ha, zero_add] at h
    have h' := imbalance_strict h (Nat.pos_of_ne_zero hn) (s - (u a).shift)
    rw [Nat.sub_add_cancel (hs a)] at h'
    exact mul_lt_mul_of_pos_left h' ha
  have hle (a) (_ : a ∈ (univ : Finset α)) :
      w a * mass (u a).gap (s - (u a).shift) ≤ w a * mass (0 : ι → ℕ) s := by
    rcases (hw a).eq_or_lt with h | h
    · simp [← h]
    by_cases hn : (u a).shift = 0
    · rw [hn,Nat.sub_zero,(Shape.zero_shift hn).2]
    · exact (hlt a h hn).le
  have h2 : ∑ a, w a * mass (0 : ι → ℕ) s ≤ mass (0 : ι → ℕ) s := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left hp.le h1
  have h3 := (sum_le_sum hle).antisymm (h2.trans hv)
  refine ⟨h1.antisymm ?_,fun a ha => ?_⟩
  · have hh := hv.trans (sum_le_sum hle)
    rw [← sum_mul] at hh
    exact (le_mul_iff_one_le_left hp).mp hh
  · by_contra hn
    exact (hlt a ha hn).ne ((sum_eq_sum_iff_of_le hle).mp h3 a (mem_univ a))

theorem mixture_eq (hw : ∀ a, 0 ≤ w a)
    (he : ∀ t, 0 < t → mixture u w t ≤ bessel 0 t ^ Fintype.card ι)
    {s : ℕ} (hs : ∀ a, (u a).shift ≤ s)
    (hv : mass (0 : ι → ℕ) s ≤ ∑ a, w a * mass (u a).gap (s - (u a).shift)) (t : ℝ) :
    mixture u w t = bessel 0 t ^ Fintype.card ι := by
  obtain ⟨h1,hz⟩ := rigidity hw he hs hv
  calc
    mixture u w t = ∑ a, w a * bessel 0 t ^ Fintype.card ι := by
      apply sum_congr rfl
      intro a _
      rcases (hw a).eq_or_lt with h | h
      · simp [← h]
      obtain ⟨hf,hg⟩ := Shape.zero_shift (hz a h)
      simp [hf,hg]
    _ = _ := by rw [← sum_mul,h1,one_mul]

#print axioms rigidity
#print axioms mixture_eq
end KiwiLean.R552.Profile

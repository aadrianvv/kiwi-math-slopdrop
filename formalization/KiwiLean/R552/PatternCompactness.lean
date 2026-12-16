import KiwiLean.R552.PatternLimits

/-!
# Compactness and the passage from individual completion ratios

Weights need not converge, and no limiting amplitudes are supplied.
Real-activity comparison at `t=1` bounds all shape masses. A subsequence
argument then realizes the convergent exposure of the fixed-block transfer.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Nat Topology
namespace KiwiLean.R552.Profile

structure Patterns (q s : ℕ) (α β : Type*) where
  shape : α → Shape (Fin q)
  shifts : ∀ a, (shape a).shift ≤ s
  states : α → ℕ → Finset β
  root : α → ℕ → β → ℝ
  entry : α → ℕ → β → Fin q → ℕ → ℝ
  positive : ∀ a n x, x ∈ states a n → 0 ≤ root a n x
  nonneg : ∀ a n x, x ∈ states a n → ∀ i j, 0 ≤ entry a n x i j
  zero : ∀ a n x, x ∈ states a n → ∀ i, entry a n x i 0 = site ((shape a).gap i) 0
  limits : ∀ a i j, Tendsto (fun z : ℕ × β => entry a z.1 z.2 i j)
    (along (states a)) (𝓝 (site ((shape a).gap i) j))

variable {q s : ℕ} {α β : Type*}

namespace Patterns
variable (p : Patterns q s α β)

def total (n : ℕ) (a : α) : ℝ := ∑ x ∈ p.states a n, p.root a n x

def row (n : ℕ) (a : α) (j : Fin q → ℕ) : ℝ :=
  ∑ x ∈ p.states a n, p.root a n x * ∏ i, p.entry a n x i (j i)

lemma row_nonneg (n : ℕ) (a : α) (j : Fin q → ℕ) : 0 ≤ p.row n a j :=
  sum_nonneg fun x hx => mul_nonneg (p.positive a n x hx)
    (prod_nonneg fun i _ => p.nonneg a n x hx i _)

lemma row_zero (n : ℕ) (a : α) :
    p.row n a 0 = p.total n a * weight (p.shape a).gap 0 := by
  rw [row,total,sum_mul]
  exact sum_congr rfl fun x hx => by simp [weight,p.zero a n x hx]

lemma row_limit {idx : ℕ → ℕ} (hidx : Tendsto idx atTop atTop)
    {w : α → ℝ} (hw : Tendsto (p.total ∘ idx) atTop (𝓝 w)) (a : α) (j : Fin q → ℕ) :
    Tendsto (fun n => p.row (idx n) a j) atTop (𝓝 (profile p.shape w a j)) := by
  have h : Tendsto (fun z : ℕ × β => ∏ i, p.entry a z.1 z.2 i (j i))
      (along (p.states a)) (𝓝 (weight (p.shape a).gap j)) :=
    tendsto_finsetProd _ fun i _ => p.limits a i (j i)
  exact weighted_error (W := p.root a) (F := fun n x => ∏ i, p.entry a n x i (j i))
    (Eventually.of_forall (p.positive a)) h hidx (tendsto_pi_nhds.mp hw a)

variable [Fintype α]

lemma row_le_box (n : ℕ) (a : α) :
    p.row n a 0 ≤ box p.shape (p.row n) 1 1 := by
  have hT : (Fintype.piFinset (fun _ : Fin q => range 1)) = {(0 : Fin q → ℕ)} := by
    simpa only [range_one] using! Fintype.piFinset_singleton (fun _ : Fin q => (0 : ℕ))
  simp only [box,hT,one_pow,prod_const_one,mul_one,sum_singleton,one_mul]
  exact single_le_sum (f := fun b => p.row n b 0) (fun _ _ => p.row_nonneg _ _ _) (mem_univ a)

/-- The retained counts contribute at most the ordinary coefficient at
each defect; the scaled part lost at defect `s` is negligible. -/
structure Covers (d : ℕ → ℕ) (P : ℕ → ℕ[X]) : Prop where
  lower : ∀ᶠ n in atTop, ∀ b ≤ q*d n,
    retainedCoeff p.shape (p.row n) b ≤ normalizedCoeff q (d n) b (P n)
  loss : Tendsto (fun n => normalizedCoeff q (d n) s (P n) -
    retainedCoeff p.shape (p.row n) s) atTop (𝓝 0)

variable {p} {d : ℕ → ℕ} {P : ℕ → ℕ[X]}

/-- A subsequential weight limit suffices to realize all retained
coefficient limits, by uniformity over the finite state sets. -/
def Covers.exposure (h : p.Covers d P) {idx : ℕ → ℕ} (hidx : Tendsto idx atTop atTop)
    {w : α → ℝ} (hw : Tendsto (p.total ∘ idx) atTop (𝓝 w)) (hw0 : 0 ≤ w) :
    Exposure q s (d ∘ idx) (P ∘ idx) α where
  shape := p.shape
  shifts := p.shifts
  amplitude := w
  nonneg := hw0
  retained := p.row ∘ idx
  pos := Eventually.of_forall fun _ _ _ => p.row_nonneg _ _ _
  lower := hidx.eventually h.lower
  loss := h.loss.comp hidx
  coefficients := p.row_limit hidx hw

variable [NeZero q]
    (hd : Tendsto d atTop atTop)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ q*d n)
    (he : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → value (P n) x ≤ value (blockPolynomial (d n) ^ q) x)
    (h : p.Covers d P)
include hd hdeg he h

lemma Covers.bounded :
    ∃ B : α → ℝ, ∀ᶠ n in atTop, p.total n ∈ Set.Icc 0 B := by
  let C := (bessel 0 1 ^ q) + 1
  refine ⟨fun a => C / weight (p.shape a).gap 0,?_⟩
  have hC : bessel 0 1 ^ q < C := lt_add_one _
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_ge_atTop (s+q*1)), hdeg,h.lower,he,
    (((series_limit (t := 1) zero_lt_one).comp hd).pow q).eventually_lt_const hC]
    with n hn hr hP hl he' hb
  have hq : 0 < q := NeZero.pos q
  have hb' : (series (d n) 1)^q < C := hb
  have hbox := box_le_normalized (p.row_nonneg n) p.shifts hn
    (hr.trans (Nat.le_mul_of_pos_left _ hq)) hP hl zero_lt_one
  have hu : normalized q (d n) (P n) 1 ≤ series (d n) 1 ^ q := by
    rw [← normalized_block hn q zero_lt_one, normalized, normalized]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he' _ (by positivity)) (by positivity)) (by positivity)
  refine ⟨fun a => sum_nonneg fun _ hx => p.positive a n _ hx,fun a => ?_⟩
  apply (le_div_iff₀ (weight_pos _ _)).mpr
  rw [← row_zero]
  exact (p.row_le_box n a).trans (hbox.trans (hu.trans hb'.le))

/-- The conclusion holds along the original sequence, not merely along
a subsequence selected to make the exceptional-pattern weights converge. -/
theorem Covers.discrepancy
    (hv : ∀ᶠ n in atTop, (blockPolynomial (d n) ^ q).coeff (q*d n-s) ≤ (P n).coeff (q*d n-s)) :
    Tendsto (fun n => Real.log (value (blockPolynomial (d n) ^ q) (q * (d n : ℝ))) -
      Real.log (value (P n) (q * (d n : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := h.bounded hd hdeg he
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨w,hw,ms,hms,hlim⟩ := (isCompact_Icc (a := (0 : α → ℝ)) (b := B)).tendsto_subseq'
    (x := p.total ∘ ns) (hns.eventually hB).frequently
  have hidx := hns.comp hms.tendsto_atTop
  exact ⟨ms, (h.exposure hidx hlim hw.1).discrepancy (hd.comp hidx)
    (hidx.eventually hdeg) (hidx.eventually he) (hidx.eventually hv)⟩

#print axioms Covers.discrepancy
end Patterns
end KiwiLean.R552.Profile

import KiwiLean.R552.ProfileRigidity
import KiwiLean.R552.BlockLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From retained coefficients to vanishing log discrepancy

The input is a finite list of shape types and retained coefficients. It
spells out the combinatorial and asymptotic data needed from the exposure
argument. The infinite limiting comparison itself is not a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Nat Topology
namespace KiwiLean.R552.Profile

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

def box (u : α → Shape ι) (A : α → (ι → ℕ) → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ a, t^(2*(u a).shift) *
    ∑ j ∈ Fintype.piFinset (fun _ : ι => range r), A a j * ∏ i, t^(2*j i)

def target (u : α → Shape ι) (A : α → (ι → ℕ) → ℝ) (s : ℕ) : ℝ :=
  ∑ a, ∑ j ∈ piAntidiag univ (s - (u a).shift), A a j

def profile (u : α → Shape ι) (w : α → ℝ) (a : α) (j : ι → ℕ) : ℝ :=
  w a * weight (u a).gap j

lemma target_limit {u : α → Shape ι} {w : α → ℝ} {A : ℕ → α → (ι → ℕ) → ℝ}
    (h : ∀ a j, Tendsto (fun n => A n a j) atTop (𝓝 (profile u w a j))) (s : ℕ) :
    Tendsto (fun n => target u (A n) s) atTop
      (𝓝 (∑ a, w a * mass (u a).gap (s - (u a).shift))) := by
  refine tendsto_finsetSum _ fun a _ => ?_
  rw [mass, mul_sum]
  exact tendsto_finsetSum _ fun j _ => h a j

lemma box_limit {u : α → Shape ι} {w : α → ℝ} {A : ℕ → α → (ι → ℕ) → ℝ}
    (h : ∀ a j, Tendsto (fun n => A n a j) atTop (𝓝 (profile u w a j))) (r : ℕ) (t : ℝ) :
    Tendsto (fun n => box u (A n) r t) atTop (𝓝 (box u (profile u w) r t)) := by
  refine tendsto_finsetSum _ fun a _ => Tendsto.const_mul _ ?_
  exact tendsto_finsetSum _ fun j _ => (h a j).mul_const _

lemma box_exhaustion (u : α → Shape ι) (w : α → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r => box u (profile u w) r t) atTop (𝓝 (mixture u w t)) := by
  apply tendsto_finsetSum
  intro a _
  have h : Tendsto (fun r => ∏ i, ∑ j ∈ range r,
      term t j * term t (j + (u a).gap i)) atTop (𝓝 (∏ i, bessel ((u a).gap i) t)) :=
    tendsto_finsetProd _ fun _ _ => (bessel_sum ht _).tendsto_sum_nat
  refine (h.const_mul (w a * t ^ (u a).free)).congr ?_
  intro r
  rw [prod_univ_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [← site_term, prod_mul_distrib,profile,weight]
  rw [prod_pow_eq_pow_sum univ (u a).gap, ← (u a).balance, pow_add]
  ring

variable {q s : ℕ} {d : ℕ → ℕ} {R : ℕ → ℝ → ℝ}

/-- Explicit hypotheses for the fixed-`q` reduction. `retained n a j` is the
sum of the scaled contributions of all patterns of type `a` with residual
vacancies `j`. The shape weights are assumed to converge along the chosen
subsequence, as encoded in `coefficients`. -/
structure Window (q s : ℕ) (d : ℕ → ℕ) (R : ℕ → ℝ → ℝ) (α : Type*) [Fintype α] where
  shape : α → Shape (Fin q)
  shifts : ∀ a, (shape a).shift ≤ s
  amplitude : α → ℝ
  nonneg : ∀ a, 0 ≤ amplitude a
  retained : ℕ → α → (Fin q → ℕ) → ℝ
  coefficients : ∀ a j, Tendsto (fun n => retained n a j) atTop
    (𝓝 (profile shape amplitude a j))
  truncations : ∀ t, 0 < t → ∀ r, ∀ᶠ n in atTop, box shape (retained n) r t ≤ R n t
  upper : ∀ t, 0 < t → ∀ᶠ n in atTop, R n t ≤ series (d n) t ^ q
  lost : ℕ → ℝ
  negligible : Tendsto lost atTop (𝓝 0)
  violation : ∀ᶠ n in atTop, blockMass q (d n) s ≤ target shape (retained n) s + lost n

variable [NeZero q] (W : Window q s d R α) (hd : Tendsto d atTop atTop)
include W hd

omit [NeZero q] in
lemma Window.limit_comparison (t : ℝ) (ht : 0 < t) :
    mixture W.shape W.amplitude t ≤ bessel 0 t ^ Fintype.card (Fin q) := by
  rw [Fintype.card_fin]
  apply le_of_tendsto' (box_exhaustion W.shape W.amplitude ht)
  intro r
  refine le_of_tendsto_of_tendsto (box_limit W.coefficients r t)
    (((series_limit ht).comp hd).pow q) ?_
  filter_upwards [W.truncations t ht r,W.upper t ht] with n hl hu
  exact hl.trans hu

omit [NeZero q] in
lemma Window.limit_target :
    mass (0 : Fin q → ℕ) s ≤
      ∑ a, W.amplitude a * mass (W.shape a).gap (s - (W.shape a).shift) := by
  simpa only [add_zero] using le_of_tendsto_of_tendsto ((blockMass_limit q s).comp hd)
    ((target_limit W.coefficients s).add W.negligible) W.violation

theorem Window.equal_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => R n t) atTop (𝓝 (bessel 0 t ^ q)) := by
  have he := mixture_eq W.nonneg (W.limit_comparison hd) W.shifts (W.limit_target hd) t
  rw [Fintype.card_fin] at he
  have h := box_exhaustion W.shape W.amplitude ht
  rw [he] at h
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    obtain ⟨r,hr⟩ := (h.eventually_const_lt hy).exists
    filter_upwards [(box_limit W.coefficients r t).eventually_const_lt hr,
      W.truncations t ht r] with n hn hR
    exact hn.trans_le hR
  · intro y hy
    filter_upwards [(((series_limit ht).comp hd).pow q).eventually_lt_const hy,
      W.upper t ht] with n hn hR
    exact hR.trans_lt hn

theorem Window.log_gap (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => Real.log (series (d n) t ^ q) - Real.log (R n t)) atTop (𝓝 0) := by
  have hn := (pow_pos (bessel_pos ht 0) q).ne'
  simpa only [sub_self, Function.comp_apply] using ((((series_limit ht).comp hd).pow q).log hn).sub
    ((W.equal_limit hd t ht).log hn)

#print axioms Window.equal_limit
#print axioms Window.log_gap
end KiwiLean.R552.Profile

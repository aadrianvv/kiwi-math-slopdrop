import KiwiLean.R552.FixedBlockGap
import Mathlib.Topology.Sequences

/-!
# Uniform completion ratios over a changing finite collection of patterns

Convergence on `along T` is uniform in the patterns retained at stage
`n`; empty families are allowed. The one-site convergence follows from
the ratio of successive completion counts alone.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Nat Topology
namespace KiwiLean.R552.Profile

variable {β : Type*}

def along (T : ℕ → Finset β) : Filter (ℕ × β) :=
  comap Prod.fst atTop ⊓ principal {p | p.2 ∈ T p.1}

lemma eventually_along {T : ℕ → Finset β} {p : ℕ × β → Prop} :
    (∀ᶠ z in along T, p z) ↔ ∀ᶠ n in atTop, ∀ x ∈ T n, p (n,x) := by
  simp only [along,eventually_inf_principal,eventually_comap,Set.mem_ofPred_eq]
  constructor
  · intro h
    filter_upwards [h] with n hn x hx
    exact hn (n,x) rfl hx
  · intro h
    filter_upwards [h] with n hn z hz hx
    subst n
    exact hn z.2 hx

lemma tendsto_along (T : ℕ → Finset β) : Tendsto Prod.fst (along T) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma weighted_error {T : ℕ → Finset β} {W F : ℕ → β → ℝ} {w c : ℝ}
    (hw : ∀ᶠ n in atTop, ∀ x ∈ T n, 0 ≤ W n x)
    (hF : Tendsto (fun z : ℕ × β => F z.1 z.2) (along T) (𝓝 c))
    {idx : ℕ → ℕ} (hidx : Tendsto idx atTop atTop)
    (hW : Tendsto (fun n => ∑ x ∈ T (idx n), W (idx n) x) atTop (𝓝 w)) :
    Tendsto (fun n => ∑ x ∈ T (idx n), W (idx n) x * F (idx n) x) atTop (𝓝 (w*c)) := by
  let L := |w|+1
  have hL : 0 < L := by unfold L; positivity
  have hwL : w < L := (le_abs_self w).trans_lt (lt_add_one _)
  have he : Tendsto (fun n => ∑ x ∈ T (idx n), W (idx n) x * (F (idx n) x - c)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hδ := div_pos hε hL
    have hu := eventually_along.mp (Metric.tendsto_nhds.mp hF (ε/L) hδ)
    filter_upwards [hidx.eventually hu,hidx.eventually hw,hW.eventually_lt_const hwL] with n hn hp hb
    rw [Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ x ∈ T (idx n), W (idx n) x * (ε/L) := by
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul, abs_of_nonneg (hp x hx)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hn x hx).le) (hp x hx)
      _ < ε := by
        rw [← sum_mul]
        exact (mul_lt_mul_of_pos_right hb hδ).trans_eq (mul_div_cancel₀ _ hL.ne')
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,sub_add_cancel,zero_add] using
    he.add (hW.mul_const c)

lemma site_succ (l j : ℕ) :
    site l (j+1) = site l j * ((j+1 : ℝ) * (j+1+l : ℝ))⁻¹ := by
  rw [site,site,show j+1+l=j+l+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  rw [← mul_inv]
  congr 1
  ring

/-- This is the one-step recursion in ABSOLUTE §3. It applies to normalized
coefficients (already divided by the zero-vacancy count and `l!`). -/
theorem site_of_steps {γ : Type*} {L : Filter γ} {l : ℕ} {a : γ → ℕ → ℝ}
    (h0 : ∀ᶠ n in L, a n 0 = site l 0)
    (h : ∀ j : ℕ, ∃ r : γ → ℝ, Tendsto r L (𝓝 (((j+1 : ℝ) * (j+1+l : ℝ))⁻¹)) ∧
        ∀ᶠ n in L, a n (j+1) = a n j * r n)
    (j : ℕ) : Tendsto (fun n => a n j) L (𝓝 (site l j)) := by
  induction j with
  | zero => exact tendsto_const_nhds.congr' (h0.mono fun _ hn => hn.symm)
  | succ j ih =>
    obtain ⟨r,hr,he⟩ := h j
    rw [site_succ]
    exact (ih.mul hr).congr' (he.mono fun _ hn => hn.symm)

#print axioms weighted_error
#print axioms site_of_steps
end KiwiLean.R552.Profile

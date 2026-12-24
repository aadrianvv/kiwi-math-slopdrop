import KiwiLean.R411.CollarCone

/-! # A comparison criterion independent of the derivative order

It suffices to find a frozen competitor G so each strict perturbation
G + ρF, |ρ| < 1, has an initial polynomial in the same cone. The
condition involves only values, not the derivatives being compared.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Polynomial

def InitialCone (n : ℕ) (b : ℝ) (H : ℝ → ℝ) :=
  ∃ p : ℝ[X], Cone n b p ∧ EqOn H (fun x => p.eval x) (Icc 0 b)

def Pairs (n : ℕ) (L b : ℝ) :=
  ∀ F : ℝ → ℝ, Frozen n L b F →
    ∃ G : ℝ → ℝ, Frozen n L b G ∧
      ∀ ρ : ℝ, |ρ| < 1 → InitialCone n b (G + fun t => ρ * F t)

variable {n k : ℕ} {d L b : ℝ} {F G : ℝ → ℝ}

theorem InitialCone.control_of_terms (hd : d ∈ Ioc 0 b) (ht : ControlsTerms n k b d)
    (hf : ContDiff ℝ k F) (hc : InitialCone n b F) :
    |iteratedDeriv k F d| ≤ (-1:ℝ)^k * iteratedDeriv k F 0 := by
  obtain ⟨p,hp,he⟩ := hc
  have hb := hd.1.trans_le hd.2
  have hu := uniqueDiffOn_Icc hb
  have he' (t : ℝ) (ht : t ∈ Icc 0 b) :
      iteratedDeriv k F t = (derivative^[k] p).eval t := by
    have hz := iteratedDerivWithin_congr (n := k) he ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt ht,
      iteratedDerivWithin_eq_iteratedDeriv hu (Alternation.smooth_eval p k).contDiffAt ht,
      Spline.eval_iterated_deriv] at hz
    exact hz
  rw [he' d ⟨hd.1.le,hd.2⟩,he' 0 (left_mem_Icc.mpr hb.le)]
  exact hp.control_of_terms hb ht

theorem InitialCone.control (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hd : d ∈ Ioc 0 (distance n k))
    (hf : ContDiff ℝ k F) (hc : InitialCone n (adjustedWidth n k d) F) :
    |iteratedDeriv k F d| ≤ (-1:ℝ)^k * iteratedDeriv k F 0 := by
  have hh := (adjusted_bounds (by omega) (by omega) hd).1
  exact hc.control_of_terms ⟨hd.1,hh.le⟩ (fun h => term_bound hk hr range hd h) hf

private theorem abs_pair {x y u v s : ℝ} (hs : |s| = 1)
    (h : ∀ ρ : ℝ, |ρ| < 1 → |x + ρ*y| ≤ s*(u + ρ*v)) :
    |y| ≤ |u| := by
  by_contra! h'
  have hy : 0 < |y| := (abs_nonneg _).trans_lt h'
  let r := (|u|/|y|+1)/2
  have hp : 0 < r := by unfold r; positivity
  have hl : r < 1 := by unfold r; linarith [(div_lt_one hy).mpr h']
  have hh := h r (by rwa [abs_of_pos hp])
  have hh' := h (-r) (by rwa [abs_neg,abs_of_pos hp])
  have hu : s*u ≤ |u| := by simpa [abs_mul,hs] using le_abs_self (s*u)
  have he : |2*r*y| ≤ |x+r*y| + |x+-r*y| := by
    rw [show 2*r*y = (x+r*y)-(x+-r*y) by ring]
    exact abs_sub _ _
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*r)] at he
  have hw : 2*r*|y| = |u|+|y| := by unfold r; field_simp
  linarith only [h',hw,he,hu,hh,hh']

theorem Pairs.dominance_of_terms (hk : k < n) (hd : d ∈ Ioc 0 b)
    (ht : ControlsTerms n k b d) (h : Pairs n L b) : FrozenDominance n k L b d := by
  intro F hf
  obtain ⟨G,hg,hc⟩ := h F hf
  have hf' : ContDiff ℝ k F := hf.1.1.of_le (by exact_mod_cast (show k ≤ n-1 by omega))
  have hg' : ContDiff ℝ k G := hg.1.1.of_le (by exact_mod_cast (show k ≤ n-1 by omega))
  refine ⟨G,hg,abs_pair (x := iteratedDeriv k G d) (v := iteratedDeriv k F 0)
    (s := (-1:ℝ)^k) (by simp) ?_⟩
  intro r hr'
  have hh : ContDiff ℝ k (fun t => r * F t) := contDiff_const.mul hf'
  have hfg : ContDiff ℝ k (G + fun t => r * F t) := hg'.add hh
  have he := (hc r hr').control_of_terms hd ht hfg
  rw [iteratedDeriv_add hg'.contDiffAt hh.contDiffAt,iteratedDeriv_const_mul_field,
    iteratedDeriv_add hg'.contDiffAt hh.contDiffAt,iteratedDeriv_const_mul_field] at he
  exact he

theorem Pairs.dominance (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hd : d ∈ Ioc 0 (distance n k))
    (h : Pairs n L (adjustedWidth n k d)) :
    FrozenDominance n k L (adjustedWidth n k d) d := by
  have hh := (adjusted_bounds (by omega) (by omega) hd).1
  exact h.dominance_of_terms (by omega) ⟨hd.1,hh.le⟩ (fun h => term_bound hk hr range hd h)

theorem karlin_of_pairs {τ : ℝ} (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : Spline.sigma n ≤ τ)
    (h : ∀ L : ℝ, 2 ≤ L → ∀ b ∈ Ioc (0:ℝ) (7/15), Pairs n L b) :
    Karlin n k τ := by
  apply karlin_of_small hk hr range hτ
  intro L hL
  apply small_of_adjusted hk hr hL
  intro d hd
  obtain ⟨hl,hu⟩ := adjusted_bounds (by omega) (by omega) hd
  apply Pairs.dominance hk hr range hd
  exact h L hL _ ⟨hd.1.trans hl,hu.trans (width_bounds (by omega) (by omega)).2.2⟩

#print axioms karlin_of_pairs
end KiwiLean.R411.Collar

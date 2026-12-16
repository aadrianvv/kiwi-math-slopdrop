import KiwiLean.R552.TraceEstimate
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The two structural inputs to LINEAR §2 for a fixed number of blocks

This limit only requires the actual energy and small-set vacancy
estimates from ABSOLUTE §1. It applies before relabeling the vertices.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

def errorRatio (d : ℕ) : ℝ := deficit G d / (d:ℝ)^4 + triangles G / (d:ℝ)^3

lemma errorRatio_nonneg {d : ℕ} (hr : G.IsRegularOfDegree d) : 0 ≤ errorRatio G d :=
  add_nonneg (div_nonneg (deficit_nonneg G hr) (by positivity))
    (div_nonneg (triangles_nonneg G) (by positivity))

theorem errorRatio_tendsto {W : ℕ → Type*} [∀ n, DecidableEq (W n)] [∀ n, Fintype (W n)]
    {q : ℕ} {d : ℕ → ℕ} {τ x : ℕ → ℝ}
    (H : ∀ n, SimpleGraph (W n)) [∀ n, DecidableRel (H n).Adj]
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (d n))
    (hord : ∀ᶠ n in atTop, Fintype.card (W n) = 2*q*d n)
    (ht : ∀ᶠ n in atTop, 0 < τ n ∧ 0 ≤ x n ∧ x n * τ n^2 = d n)
    (h5 : ∀ᶠ n in atTop, ∀ A : Finset (W n), A.card ≤ 5 →
      (τ n / (2*d n))^5 ≤ freeProbability (H n) (x n) A)
    (h3 : ∀ᶠ n in atTop, ∀ A : Finset (W n), A.card ≤ 3 →
      (τ n / (2*d n))^3 ≤ freeProbability (H n) (x n) A)
    (he : Tendsto (fun n => localEnergy (H n) (x n) / (τ n)^3) atTop (𝓝 0)) :
    Tendsto (fun n => errorRatio (H n) (d n)) atTop (𝓝 0) := by
  let c : ℝ := 2*q
  have hh : Tendsto (fun n => (3072*c+16)*(localEnergy (H n) (x n)/τ n^3) +
      24*c^3 / (d n : ℝ)) atTop (𝓝 0) := by
    simpa using (he.const_mul (3072*c+16)).add
      ((tendsto_const_nhds (x := (24:ℝ)*c^3)).div_atTop
        (tendsto_natCast_atTop_atTop.comp hd))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (hreg.mono fun n h => errorRatio_nonneg (H n) h) ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0), hreg, hord, ht, h5, h3]
    with n hn hr ho ht' h5' h3'
  have hf : (Fintype.card (W n) : ℝ) / (d n : ℝ) = c := by
    rw [ho,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
    simp [c]
  exact (trace_estimate (H n) hr hn ht'.1 ht'.2.1 ht'.2.2 h5' h3').trans_eq (by rw [hf])

#print axioms errorRatio_tendsto
end KiwiLean.R552.Switch

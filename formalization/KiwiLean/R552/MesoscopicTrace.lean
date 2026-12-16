import KiwiLean.R552.TraceLimit
import KiwiLean.R552.JointVacancies
import KiwiLean.R552.BlockVacancyNormalization

/-!
# Mesoscopic error without a vacancy premise

The necessary three- and five-vertex lower bounds are consequences
of the actual vertex-deletion law. Only the local degree/triangle
second-moment limit is used here as an asymptotic input.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology
namespace KiwiLean.R552.Switch

theorem small_sets_free {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hr : G.IsRegularOfDegree d) (hd : 0 < d)
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24) (ht : 0 < τ) (htU : τ/d ≤ 1/4)
    (hm : x*τ^2 = d) {j : ℕ} (hj : j ≤ 6) (A : Finset V) (ha : A.card ≤ j) :
    (τ/(2*d))^j ≤ freeProbability G x A := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := (jointVacancy_after_small_deletion G hr hd hx hxU (div_pos ht hd') htU
    (vacancy_scale_from_tau hd' hm) ∅ A (by simp) (by simpa using ha.trans hj)).1
  rw [avoidVertices_empty] at h
  rw [show τ/(2*d) = (τ/d)/2 by ring]
  exact (pow_le_pow_of_le_one (by positivity) (by linarith : (τ/d)/2 ≤ 1) ha).trans h

theorem trace_from_energy {W : ℕ → Type*} [∀ n, DecidableEq (W n)] [∀ n, Fintype (W n)]
    {q : ℕ} {d : ℕ → ℕ} {τ x : ℕ → ℝ}
    (H : ∀ n, SimpleGraph (W n)) [∀ n, DecidableRel (H n).Adj]
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (d n))
    (hord : ∀ᶠ n in atTop, Fintype.card (W n) = 2*q*d n)
    (ht : ∀ᶠ n in atTop, 0 < τ n ∧ τ n / d n ≤ 1/4 ∧
      0 < x n ∧ x n ≤ 1/24 ∧ x n * τ n^2 = d n)
    (he : Tendsto (fun n => localEnergy (H n) (x n) / (τ n)^3) atTop (𝓝 0)) :
    Tendsto (fun n => errorRatio (H n) (d n)) atTop (𝓝 0) := by
  have hh (j : ℕ) (hj : j ≤ 6) : ∀ᶠ n in atTop, ∀ A : Finset (W n), A.card ≤ j →
      (τ n / (2*d n))^j ≤ freeProbability (H n) (x n) A := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0),hreg,ht] with n hn hr hs
    exact small_sets_free (H n) hr hn hs.2.2.1 hs.2.2.2.1 hs.1 hs.2.1 hs.2.2.2.2 hj
  exact errorRatio_tendsto H hd hreg hord
    (ht.mono fun _ hs => ⟨hs.1,hs.2.2.1.le,hs.2.2.2.2⟩) (hh 5 (by decide)) (hh 3 (by decide)) he

#print axioms trace_from_energy
end KiwiLean.R552.Switch

import KiwiLean.S0003.FactorialBound
import KiwiLean.S0003.ZeroLimit

/-! A Poisson zero-count limit for sparse meshes. Neighbouring
labels may be strongly dependent. No product structure, fixed
sample law, or independence of distant regions is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]

structure Experiment (α Ω : Type*) [LinearOrder α] [MeasurableSpace Ω] where
  grid : Mesh α
  law : Measure Ω
  prob : IsProbabilityMeasure law
  event : α → Set Ω
  meas : ∀ i, MeasurableSet (event i)
  weight : α → ℝ
  nn : ∀ i, 0 ≤ weight i
  degree : ℝ
  deg_nn : 0 ≤ degree
  deg : ∀ i, ((grid.around i).card:ℝ) ≤ degree
  cap : ℝ
  cap_nn : 0 ≤ cap
  bound : ∀ i ∈ grid.sites, weight i ≤ cap

attribute [instance] Experiment.prob

namespace Experiment
variable (E : Experiment α Ω)

def mass := E.grid.mass E.weight
def symmetric := E.grid.symmetric E.weight
def coeff := moment E.law (E.grid.keep E.event) E.grid.sites
def zero := E.law.real (noneHit E.event E.grid.sites)
def expense (k : ℕ) (e r : ℝ) :=
  (E.grid.sites.card:ℝ)^k*(k*E.degree*r+e)

structure Accuracy (k : ℕ) (e r : ℝ) : Prop where
  en : 0 ≤ e
  rn : 0 ≤ r
  far : ∀ t ∈ E.grid.layer k, |E.law.real (joint E.event t) - ∏ i ∈ t, E.weight i| ≤ e
  extra : ∀ t ∈ E.grid.layer k, ∀ j ∈ E.grid.fringe t,
    E.law.real (joint E.event (insert j t)) ≤ r

lemma factorial_estimate {k : ℕ} {e r : ℝ} (h : E.Accuracy k e r) :
    |E.coeff k-E.symmetric k| ≤ E.expense k e r :=
  E.grid.factorial_bound k E.deg E.deg_nn h.en h.rn h.far h.extra

lemma remainder (m : ℕ) : |E.zero-∑ k ∈ Finset.range (m+1), (-1:ℝ)^k*E.coeff k| ≤ E.coeff m := by
  unfold zero
  rw [←E.grid.keep_none E.event]
  exact bonferroni (E.grid.keep_meas E.meas) _ _

lemma recurrence (k : ℕ) :
    E.symmetric k*(E.mass-k*(E.degree*E.cap))/(k+1:ℝ) ≤ E.symmetric (k+1) ∧
    E.symmetric (k+1) ≤ E.symmetric k*E.mass/(k+1:ℝ) :=
  E.grid.symmetric_bounds E.nn E.deg E.cap_nn E.bound k

end Experiment

structure Sparse (E : ι → Experiment α Ω) (l : Filter ι) (u : ℝ) : Prop where
  intensity : Tendsto (fun i => (E i).mass) l (𝓝 u)
  light : Tendsto (fun i => (E i).degree*(E i).cap) l (𝓝 0)
  fees : ∀ k : ℕ, ∃ e r : ι → ℝ,
    (∀ᶠ i in l, (E i).Accuracy k (e i) (r i)) ∧
    Tendsto (fun i => (E i).expense k (e i) (r i)) l (𝓝 0)

namespace Sparse
variable {E : ι → Experiment α Ω} {l : Filter ι} {u : ℝ} (h : Sparse E l u)
include h

theorem symmetric_limit (k : ℕ) :
    Tendsto (fun i => (E i).symmetric k) l (𝓝 (u^k/(k.factorial:ℝ))) := by
  induction k with
  | zero =>
    simp only [Experiment.symmetric,Mesh.symmetric,Mesh.layer_zero,Finset.sum_singleton,
      Finset.prod_empty,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    exact tendsto_const_nhds
  | succ k ih =>
    have H := (ih.mul h.intensity).div_const (k+1:ℝ)
    have L := (ih.mul (h.intensity.sub (h.light.const_mul (k:ℝ)))).div_const (k+1:ℝ)
    have A : u^k/(k.factorial:ℝ)*u/(k+1:ℝ) = u^(k+1)/((k+1).factorial:ℝ) := by
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp
    rw [mul_zero,sub_zero,A] at L
    rw [A] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le L H
      (fun i => ((E i).recurrence k).1) (fun i => ((E i).recurrence k).2)

theorem coefficient_limit (k : ℕ) :
    Tendsto (fun i => (E i).coeff k) l (𝓝 (u^k/(k.factorial:ℝ))) := by
  obtain ⟨e,r,b,t⟩ := h.fees k
  have K := h.symmetric_limit k
  have A := K.sub t
  have B := K.add t
  rw [sub_zero] at A
  rw [add_zero] at B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
  · filter_upwards [b] with i hi
    have H := abs_le.mp ((E i).factorial_estimate hi)
    linarith
  filter_upwards [b] with i hi
  have H := abs_le.mp ((E i).factorial_estimate hi)
  linarith

theorem probability_zero : Tendsto (fun i => (E i).zero) l (𝓝 (exp (-u))) :=
  zero_limit h.coefficient_limit (fun i => (E i).remainder)

end Sparse
end KiwiLean.S0003

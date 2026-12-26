import KiwiLean.S0003.ShortStay
import KiwiLean.S0003.UnitOccupation
import KiwiLean.S0003.Coverage

/-! Initial hitting estimate for a single target. The two
probabilistic inputs are a one-time heat bound on a ball and
a short-time mean-square displacement estimate after each first
entrance in a deterministic finite scan. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

def hitCoeff (β : ℕ) (c A b : ℝ) :=
  2 / c * (A * (b ^ (-(β:ℝ)/2) * Gamma ((β:ℝ)/2)))

lemma potential_scale {r b c : ℝ} (rp : 0 < r) (bp : 0 < b) (cp : 0 < c)
    (β : ℕ) (A : ℝ) :
    A*r^(β+2) * ((b*r) ^ (-((β:ℝ)/2)) * Gamma ((β:ℝ)/2)) =
      c*r^2 * (hitCoeff β c A b * √(r^β)/2) := by
  have E : √(r^β) = r^((β:ℝ)/2) := by
    rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul rp.le,mul_one_div]
  unfold hitCoeff
  rw [neg_div,mul_rpow bp.le rp.le,rpow_neg rp.le,← E,pow_add,
    ← sq_sqrt (pow_pos rp β).le]
  rw [sqrt_sq (sqrt_nonneg _)]
  have p := sqrt_pos.2 (pow_pos rp β)
  field_simp

variable {Ω M : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M] {μ : Measure Ω}
  [IsFiniteMeasure μ] {X : Ω → ℝ → M} {z : M} {r c H A b : ℝ} {β : ℕ}

def ScanMoment (μ : Measure Ω) (X : Ω → ℝ → M) (H : ℝ) (z : M) (r : ℝ) : Prop :=
  ∀ s : Finset ℝ, (∀ q ∈ s, q ∈ Icc (0:ℝ) 1) → ∀ q ∈ s, ∀ t ∈ Ioc q (q+1),
    let E := early (visit (Function.swap X) z (2*r)) s q
    IntegrableOn (fun ω => dist (X ω t) (X ω q)^2) E μ ∧
    ∫ ω in E, dist (X ω t) (X ω q)^2 ∂μ ≤ H * (t-q) * μ.real E

theorem unit_hit (rp : 0 < r) (cp : 0 < c) (cr : c*r^2 ≤ 1) (hn : 0 ≤ H)
    (ch : H*c ≤ 1/2) (an : 0 ≤ A) (bp : 0 < b) (d : 0 < β)
    (ct : ∀ ω, Continuous (X ω)) (m : ∀ t, Measurable fun ω => dist (X ω t) z)
    (inc : ScanMoment μ X H z r)
    (heat : ∀ t ∈ Ioc (0:ℝ) 2, μ.real (visit (Function.swap X) z (3*r) t) ≤
      A*r^(β+2) * gaussian ((β:ℝ)/2) (b*r) t)
    {ρ : ℝ} (ρr : ρ ≤ r) :
    μ.real (vacancy X 1 ρ z)ᶜ ≤ hitCoeff β c A b * √(r^β) := by
  have mv (a t : ℝ) : MeasurableSet (visit (Function.swap X) z a t) :=
    measurableSet_lt (m t) measurable_const
  have B : c*r^2 * (μ.real (vacancy X 1 ρ z)ᶜ/2) ≤ A*r^(β+2) *
      ((b*r) ^ (-((β:ℝ)/2)) * Gamma ((β:ℝ)/2)) := by
    refine unit_occupation μ (by positivity) cr (mv (2*r)) (mv (3*r)) ?_ ?_ ?_
      (by positivity) (by positivity) (by positivity) heat
    · exact fun ω => isOpen_lt ((ct ω).dist continuous_const) continuous_const
    · intro ω e
      obtain ⟨t,ht,u⟩ : ∃ t ∈ Icc (0:ℝ) 1, dist z (X ω t) ≤ ρ := not_not.mp e
      refine ⟨t,ht,?_⟩
      change dist (X ω t) z < 2*r
      rw [dist_comm]
      linarith
    intro s w q hq t ht
    obtain ⟨I,R⟩ := inc s w q hq t ⟨ht.1,ht.2.trans (by linarith)⟩
    exact visit_stay rp hn ch ht.2 (mv (2*r)) I R
  rw [potential_scale rp bp cp] at B
  have U := le_of_mul_le_mul_left B (by positivity : 0 < c*r^2)
  linarith

end Rayleigh
end KiwiLean.S0003

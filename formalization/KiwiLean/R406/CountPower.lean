import KiwiLean.R406.Staircase
import KiwiLean.R406.Profile

/-! A monotone count obeying the phase relation has a pure power law
with a uniform error of at most 5/7. The exponent is the unique positive
unit moment of the log-coordinate kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

namespace Staircase
variable {k N : ℝ → ℝ} (p : Staircase k N)
include p

theorem approximate :
    ∃ F, Profile k F ∧ ∀ s, |N s - F s| ≤ 5/7 := by
  choose F h using p.converge
  have B (s : ℝ) : |N s - F s| ≤ 5/7 :=
    le_of_tendsto ((tendsto_const_nhds.sub (h s)).abs)
      (Eventually.of_forall fun n => (p.estimate n).2.2.1 s)
  have nn (s : ℝ) : 0 ≤ F s :=
    ge_of_tendsto (h s) (Eventually.of_forall fun n => (p.estimate n).1 s)
  have M : Monotone F := by
    intro x y xy
    exact le_of_tendsto_of_tendsto (h x) (h y)
      (Eventually.of_forall fun n => (p.estimate n).2.1 xy)
  have bound (s : ℝ) := (p.int s).add (p.kernel.integrable.mul_const (5/7))
  have L (s t : ℝ) : Tendsto (fun n => k t * smooth k N n (s+t)) atTop
      (𝓝 (k t * F (s+t))) := (h (s+t)).const_mul _
  have b (s : ℝ) (n : ℕ) (t : ℝ) :
      ‖k t * smooth k N n (s+t)‖ ≤ k t * N (s+t) + k t * (5/7) := by
    rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (p.kernel.pos t).le ((p.estimate n).1 _)),
      ←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.kernel.pos _).le
    linarith [(abs_le.mp ((p.estimate n).2.2.1 (s+t))).1]
  have E : Reproduced k F := by
    constructor
    · intro s
      apply (bound s).mono'
      · exact (p.kernel.continuous.measurable.mul
          (M.measurable.comp (measurable_const.add measurable_id'))).aestronglyMeasurable
      apply ae_of_all
      intro t
      exact le_of_tendsto (L s t).norm (Eventually.of_forall fun n => b s n t)
    · intro s
      have A := tendsto_integral_of_dominated_convergence _
        (F := fun n t => k t * smooth k N n (s+t))
        (fun n => ((p.estimate n).2.2.2 s).aestronglyMeasurable) (bound s)
        (fun n => ae_of_all _ (b s n)) (ae_of_all _ (L s))
      have C : Tendsto (fun n => smooth k N (n+1) s) atTop (𝓝 (F s)) :=
        (h s).comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique A C
  obtain ⟨s,hs⟩ := p.one
  have pos : 0 < F s := by linarith [(abs_le.mp (B s)).2]
  exact ⟨F,⟨p.kernel,E,E.positive p.kernel nn pos,M⟩,B⟩

theorem power :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ UnitMoment k b ∧ ∀ s, |N s - C * exp (b*s)| ≤ 5/7 := by
  obtain ⟨F,P,B⟩ := p.approximate
  obtain ⟨b,hb,m,e⟩ := P.exponential
  exact ⟨b,F 0,hb,P.pos 0,m,fun s => by rw [←e]; exact B s⟩

#print axioms power
end Staircase
end KiwiLean.R406

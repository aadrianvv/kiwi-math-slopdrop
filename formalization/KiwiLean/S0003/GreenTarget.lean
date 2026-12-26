import KiwiLean.S0003.DurationBound
import KiwiLean.S0003.SpectralMatch

/-! A killed process on a separated target. The index type enumerates
groups, each carrying a family of candidate probability distributions.
The cost uses the sum of the individual capacities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh

structure Killed (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (sizes : ι → ℝ)
    (β : ℕ) (V g C H J r : ℝ) where
  Q : Form F
  K : Submodule ℝ F
  ground : Ground Q K
  flow : Flow ground
  path : ℝ → ℝ
  observation : Observation flow path C
  volume : Q.V = V
  gap : Q.g = g
  equilibrium : Equilibrium Q K
  cap : 0 < capacity Q K
  Ω : ι → Type
  G : (∀ i, Ω i) → ι → ι → ℝ
  test : ∀ s w, mix s (G w) ∈ energyBounds equilibrium.trace
  recover : ∀ b ∈ energyBounds equilibrium.trace, ∃ s w, mix s (G w) ≤ b
  comp : Comparison Ω sizes G (H*outerRadius J r) (H/outerRadius J r^β)

structure Target (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (sizes : ι → ℝ)
    (β : ℕ) (V g C H J r t p prob : ℝ) extends Killed F sizes β V g C H J r where
  event : path t = prob
  hit : |path 1 - 1| ≤ p

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] [Nonempty ι] {sizes : ι → ℝ}
    {β : ℕ} {V g C H J r p prob U κ u : ℝ}

def Target.matching (a : Target F sizes β V g C H J r (V*u/(κ*r^β)) p prob)
    (rp : 0 < r) (dp : 0 < outerRadius J r) (hp : 0 ≤ H) (kp : 0 < κ) (up : 0 < u)
    (size : (∑ i, sizes i) ≤ U*r^β)
    (localBound : H*outerRadius J r + H*U*(r/outerRadius J r)^β ≤ 1/2)
    (small : deviation β J (2*H) (2*H*U) (U/(V*g)) r ≤ 1) :
    SpectralMatch F V g C (2 * U * r^β / V) (V*u/(κ*r^β)) p
      (U / κ * (u * deviation β J (2*H) (2*H*U) (U/(V*g)) r))
      prob ((∑ i, sizes i) * u / (κ*r^β)) := by
  have B := duration_bound a.equilibrium a.cap a.test a.recover rp dp hp kp up
    a.comp size localBound (by rw [a.volume,a.gap];exact small)
  rw [a.volume,a.gap] at B
  exact ⟨a.Q,a.K,a.ground,a.flow,a.path,a.observation,a.volume,a.gap,a.event,B.1,a.hit,B.2⟩

#print axioms Target.matching
end KiwiLean.S0003.Green

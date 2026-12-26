import KiwiLean.R007.ExactCompleteLateLimit
import KiwiLean.R007.ExactRealizedCentralRecord
import KiwiLean.R007.ExactRealizableUniform

/-! Compact-uniform local limit on the realized quarter split. The same
continuous positive kernel works on every compact set of eight marks. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT SharedIncoming
open scoped ENNReal Topology RealInnerProductSpace

def UniformLatePrice (K : Arrival → ℝ) : Prop :=
  ∀ C : Set Arrival, IsCompact C → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ X : QuarterInput n, X.obs ∈ C → |X.price - K X.obs| < ε

theorem uniform_late_price {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (J : FourWing (1/4) b →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ v, HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊ ^ 2)) P) :
    UniformLatePrice (actualLateKernel quarter_pos quarter_lt_b J) := by
  intro C hc ε ep
  apply uniform_on_realized_records (fun _ => QuarterInput.obs) (fun _ => QuarterInput.price)
    _ C hc (actual_late_kernel_continuous_pos quarter_pos quarter_lt_b J law).1.continuousOn _ ep
  intro size hs w q _ conv
  have sc := hs.tendsto_atTop
  have split := (quarter_split_asymptotic (fun k => temperature (size k))
    (fun k => temperature_pos _) (temperature_large.comp sc)).1
  obtain ⟨sx, rest⟩ := (Prod.tendsto_iff _ _).mp conv
  obtain ⟨sy, both⟩ := (Prod.tendsto_iff _ _).mp rest
  obtain ⟨tx, ty⟩ := (Prod.tendsto_iff _ _).mp both
  let S : SharedIncoming (1/4) size :=
    { L := fun k => quarterSide (temperature (size k))
      w := fun k => (w k).w
      v := fun k => (w k).v
      lp := fun k => (w k).lp
      x := fun k => (w k).x
      y := fun k => (w k).y
      u := q.1
      z := q.2.1
      A := q.2.2.1
      B := q.2.2.2
      cut := by simpa only [knot, Nat.cast_zero, add_zero] using split
      sx := sx
      sy := sy
      tx := tx
      ty := ty }
  exact S.complete_late_price_limit sc (fun _ => rfl) J law

theorem exists_uniform_late_price :
    ∃ K : Arrival → ℝ, Continuous K ∧ (∀ q, 0 < K q) ∧ UniformLatePrice K := by
  obtain ⟨Ω, ms, P, pr, J, law⟩ := KiwiLean.P4a.Isonormal.exists_family (FourWing (1/4) b)
  obtain ⟨cont, pos⟩ := actual_late_kernel_continuous_pos quarter_pos quarter_lt_b J law
  exact ⟨_, cont, pos, uniform_late_price J law⟩

#print axioms exists_uniform_late_price
end KiwiLean.R007.BlockFourier.MacroBridge

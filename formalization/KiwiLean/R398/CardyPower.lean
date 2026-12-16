import KiwiLean.R398.CardyMoments

/-!
# Crossing surveys give the transform

All mean and variance assumptions are now discharged by two pairs of
fresh lattice crossing probabilities. Existence of suitable exploration
histories, mark transport and the quantitative approximation to the
normalized Cardy formula are still inputs, as is geometric capture.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

structure InspectedTrace {U : Set Site} (T : Trace U) (ε K A M b : ℝ) : Prop where
  start : ∀ i : T.Index, (T.block i).Active →
    (T.block i).start.clock ≤ log (radius U)/2
  inspect : ∀ i : T.Index, (T.block i).Active → Inspected (T.block i) ε K A
  capture : Captures U T.terminal ε (M * ε ^ (1/2:ℝ)) (M * ε ^ b)

def CrossingPower : Prop :=
  ∃ q b A M K₀ : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ ∀ K : ℝ, K₀ ≤ K →
    ∃ R₀ : ℝ, ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ T : Trace U, InspectedTrace T (radius U ^ (-q)) K A M b

theorem fine_mesh {q r : ℝ} (qp : 0 < q) (rp : 0 < r) :
    ∀ᶠ R : ℝ in atTop, mesh (R^(-q)) ≤ r := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop qp).eventually (eventually_ge_atTop (1/r))] with R le large
  have pos := zero_lt_one.trans_le le
  have u : R^(-q) ≤ 1 := rpow_le_one_of_one_le_of_nonpos le (by linarith)
  refine (pow_le_of_le_one (by positivity : 0 ≤ R^(-q)) u (by decide : (10:ℕ) ≠ 0)).trans ?_
  rw [rpow_neg pos.le,← one_div,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ rp] at large
  linarith only [large]

theorem CrossingPower.driving (H : CrossingPower) : DrivingPower := by
  obtain ⟨q,b,A,M,K₀,qp,bp,ap,witness⟩ := H
  obtain ⟨r,J,reg⟩ := exists_uniform regular_mem ap
  obtain ⟨s,I,sk⟩ := exists_uniform skew_mem ap
  obtain ⟨N,hn⟩ := eventually_atTop.mp (fine_mesh qp (lt_min reg.positive sk.positive))
  refine ⟨q,b,measuredK A J I,M,K₀,qp,bp,ap.trans (measured_ge ap reg.error sk.error),?_⟩
  intro K large
  obtain ⟨R₀,start⟩ := witness K large
  refine ⟨max R₀ (max 1 N),?_⟩
  intro U dom big
  obtain ⟨r,big⟩ := max_le_iff.mp big
  obtain ⟨rp,enough⟩ := max_le_iff.mp big
  obtain ⟨T,ins⟩ := start U dom r
  have p := zero_lt_one.trans_le rp
  exact ⟨T,ins.start,fun i active => (ins.inspect i active).driving (T.testable dom.1 i)
    (by positivity) ap reg sk (hn _ enough),ins.capture⟩

theorem CrossingPower.transform_power (H : CrossingPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := H.driving.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy

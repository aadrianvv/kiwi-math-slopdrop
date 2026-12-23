import KiwiLean.R404.TriangularTerminalRecords
/-! An actual terminal exterior record has the original wired characteristic
function, including when its exterior is infinite. Its Fourier suppression
therefore requires no truncation of the finite cluster. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular.ReservoirExploration

theorem terminal_characteristic_le_wired {M:Type*} [Countable M] {r:ℕ}
    (X:ReservoirExploration r M) (hr:0<r) (p:Icc (0:ℝ) 1) (θ B:ℝ) {κ:ℝ} (hk:0≤κ)
    (wired:∀m i,‖∫ n,latticePhase θ n ∂(X.layout m).wiredMassLaw i p‖ ≤ Real.exp (-κ)) :
    ‖shellCharacteristic (lastShellMass p r) θ‖ ≤
      (siteLaw p).real ((X.terminalPartition hr p).badEvent B) +
      (siteLaw p).real (finiteShell (terminalShell clusterRadius (r:ℝ)) clusterVolume) * Real.exp (-(κ*B)) := by
  refine (X.terminalPartition hr p).countable_shellCharacteristic_le_bad_add
    (terminalShell_measurable measurable_clusterRadius _) measurable_clusterVolume θ hk ?_ B
  intro q hq i
  have move := X.terminal_conditional_wiredMassLaw hr p hq i
  have val:=wired q.1 (X.terminalIndex q i)
  change ‖∫ n,latticePhase θ n ∂(X.terminalLayout q).wiredMassLaw (X.terminalIndex q i) p‖ ≤ _ at val
  rw [←move,integral_map (X.measurable_terminalHiddenMass q i).aemeasurable
    (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at val
  exact val

#print axioms terminal_characteristic_le_wired
end KiwiLean.R404.Triangular.ReservoirExploration

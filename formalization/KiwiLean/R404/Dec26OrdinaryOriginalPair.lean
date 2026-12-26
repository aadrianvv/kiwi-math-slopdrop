import KiwiLean.R404.Dec26OrdinaryMicroscopicLabels
import KiwiLean.R404.Dec24GPSLiteralTileState

/-! The original full four-corner boundary-gauge Schramm--Smirnov state,
not just a separately supplied Cartesian chart state, contains every
microscopic bit of the source field at mesh 1/(n+1). Recover it on the
CCK common (quad state, oriented loops) coupling by a fixed Borel map. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory GPSPlane GPSQuad
open scoped ENNReal Topology Classical

def originalAsk (s : Bound) (q : Quad GPSPlane.Plane) : Prop := GPSBoundary.fromChart q ∈ s.crossed

theorem originalAsk_meas (q : Quad GPSPlane.Plane) : MeasurableSet {s : Bound | originalAsk s q} := by
  apply IsClosed.measurableSet
  simpa only [originalAsk,GPSHereditary.miss,Set.compl_ofPred,not_not] using
    (GPSHereditary.isOpen_miss (r := boundOrder) (GPSBoundary.fromChart q)).isClosed_compl

theorem originalAsk_literal (n : ℕ) (w : Config) (q : Quad GPSPlane.Plane) :
    originalAsk (literalSource.encode n w) q ↔ q ∈ (GPSPlane.encode (n+1:ℕ)
      (by exact_mod_cast Nat.zero_lt_succ n) w).crossed := by
  exact ((literalSource.physical n w (GPSBoundary.fromChart q)).trans
    (embeddedCrossed_chart _ q)).trans (encode_exact _ _ _ q).symm

def ordinaryLabels (n : ℕ) : Bound → Config :=
  GPSPlane.readLabels (R := (n+1 : ℕ)) (by exact_mod_cast Nat.zero_lt_succ n) originalAsk

theorem ordinaryLabels_literal (n : ℕ) (w : Config) : ordinaryLabels n (literalSource.encode n w) = w :=
  GPSPlane.readLabels_recovers _ (literalSource.encode n) originalAsk (originalAsk_literal n) w

theorem recover_actual_pair {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableEq E]
    (μ : Measure Ω) (π : Measure Config) (loops : ℕ → Config → E) (ml : ∀ n, Measurable (loops n))
    (U : ℕ → Ω → Bound × E)
    (law : ∀ n, MeasurePreserving (U n) μ (π.map fun w => (literalSource.encode n w,loops n w))) :
    (∀ n, MeasurePreserving (fun z => ordinaryLabels n (U n z).1) μ π) ∧
    ∀ n, ∀ᵐ z ∂μ, loops n (ordinaryLabels n (U n z).1) = (U n z).2 := by
  have H (n : ℕ) := GPSPlane.coupled_labels_of_state_loops μ π
    (R := (n+1:ℕ)) (by exact_mod_cast Nat.zero_lt_succ n) (literalSource.encode n)
    (literalSource.measurable n) originalAsk originalAsk_meas (originalAsk_literal n) (loops n) (ml n) (U n) (law n)
  exact ⟨fun n => (H n).1,fun n => (H n).2⟩

#print axioms ordinaryLabels_literal
#print axioms recover_actual_pair
end KiwiLean.R404.Triangular.DiskThreshold
end



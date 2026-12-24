import KiwiLean.R412.ForestDensity
import KiwiLean.R412.ClockGrid

/-!
# R412: the simultaneous weighted grid on a forest trial

There is no assumed bound on quotient distances, coherent costs
or the mass of observed bands. This addresses accepted runs.
The remaining input is the deterministic chart test for each
reconstruction and bin rule, not a probability estimate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Tuples PrivateGrid

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I]
  [Nonempty I] [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

def T₀ : ℝ := 10*(1000000*R.Δ:ℝ)*(partitionCount R.b (Fintype.card X))
def auxiliary : Finset X := univ.filter R.aux

def threshold (a : ℕ) := 4 * Tuples.budget (((partitionCount R.b (Fintype.card X)):ℝ)*separationFactor R.b R.T₀)
  (R.densityFactor*R.budget) (levels (Fintype.card X)) a (Fintype.card X) R.auxiliary.card

variable {R} (T : R.Trial) (H : R.LocalTests)

include H

theorem Trial.partitions : Nonempty (Series T.D (levels (Fintype.card X)) (partitionCount R.b (Fintype.card X))) := by
  let _ := H.connected.nonempty
  exact advertised_series T.D R.b

theorem Trial.grid {A G : Type*} [Fintype A] [Fintype G] [Nonempty G]
    (P : Series T.D (levels (Fintype.card X)) (partitionCount R.b (Fintype.card X))) (L : A → Grid X G R.b → X → X → Prop)
    (r : A → ℝ) (hr : ∀ i, 1 ≤ r i)
    (hrel : ∀ i, Clustered (L i))
    (ht : ∀ i, ChartTest P R.auxiliary R.b R.T₀ (r i) (L i)) :
    let w := fun i => observed R.sheet.labels labelVertex T.D (r i)
    let w₀ := R.threshold (Fintype.card A)
    2 * mass (overload w L w₀) ≤ Fintype.card (Grid X G R.b) ∧
    ∃ t : ℝ, HasSum (rejectPrefix (overload w L w₀)) t ∧ t ≤ 2 := by
  let _ := H.connected.nonempty
  have hb : 1 ≤ R.b := by exact_mod_cast T.O.one
  have hT : 0 ≤ R.T₀ := by unfold T₀; positivity
  have hh := (T.chart_coherent H).clock_grid (T.chart_valid H) T.O.input T.complete T.start
    T.passing T.O.volume R.b hb P R.auxiliary hT L r hr hrel ht
    (fun x z => (T.distance H x z).1.trans (T.distance H x z).2)
  rw [T.O.labels,T.cost_eq H,T.budget_eq] at hh
  exact hh

end KiwiLean.R412.Routing.Scheme

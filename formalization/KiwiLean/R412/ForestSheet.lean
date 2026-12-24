import KiwiLean.R412.ScaleTable
import KiwiLean.R412.TransportSearch
import KiwiLean.R412.ForestWitness

/-!
# R412: the concrete forest matrix and manuscript scales

The remaining discrete choices name the graph, oriented links,
anchor vertices, tree list, ruler data and constants. The label
family, masses, scales, number of levels, word coordinates, load
budget, and finite LP are derived, not additional guesses.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

structure Scheme (X J I B L E : Type*) where
  graph : SimpleGraph X
  atlas : Atlas X B L
  plan : StarPlan atlas E
  anchor : J → X
  trees : I → SimpleGraph X
  b : ℕ
  Δ : ℕ
  D : ℕ
  W : ℕ
  steps : E → ℕ
  ruler : ∀ e, Ruler X (steps e) D
  support : E → Finset X
  aux : X → Prop

namespace Scheme

variable {X J I B L E : Type*} (R : Scheme X J I B L E)

def radius := 100*R.Δ*R.D
def budget := 10^14*(R.b+1)^8*R.Δ^2*R.W*R.D

theorem radius_eq : (R.radius:ℝ) = 100*R.Δ*R.D := by simp [radius]
theorem budget_eq : (R.budget:ℝ) = loadBudget R.b R.Δ R.W R.D := by norm_num [budget,loadBudget]

variable [Fintype X] [Fintype J] [Fintype I] [Nonempty I] [Fintype L] [DecidableEq L]

abbrev N := ScaleTable.last (Fintype.card X) R.b
abbrev k := ScaleTable.depth (Fintype.card X) R.b
abbrev M := 4096*R.k

def sheet : Sheet X (J × I × X) B L E R.N where
  graph := R.graph
  atlas := R.atlas
  parts := R.plan.parts
  D := R.D
  steps := R.steps
  ruler := R.ruler
  support := R.support
  labels := treeLabels R.graph R.anchor R.trees R.radius
  z := labelVertex
  den := Fintype.card I
  uniform := forest_uniform _ _ _
  scale := ScaleTable.entry (Fintype.card X) R.b
  K := R.budget

variable [Fintype E]

structure Checks : Prop where
  gates : StarPlan.GateEnds (S := R.sheet) R.plan
  auxiliary : StarPlan.AuxEnds (S := R.sheet) R.plan R.aux
  sides : StarPlan.LocalSides (S := R.sheet) R.plan
  paths : ∀ x y, ∃ p, R.atlas.path x y p
  allowance : StarPlan.allowance (Fintype.card E) (Fintype.card L) ≤ R.b

variable {R}

theorem Checks.schedule (H : R.Checks) (x : X) : R.sheet.Schedule R.aux R.b R.M := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  exact R.plan.schedule (S := R.sheet) rfl H.gates H.auxiliary H.sides H.paths
    (by exact_mod_cast H.allowance) (ScaleTable.stop _) (ScaleTable.count _ hn)
    (by exact_mod_cast ScaleTable.size R.b hn) (ScaleTable.recurrence _)

variable {Y U P : Type*} [Fintype U] [Fintype P] [MetricSpace Y]
  {F : Interpolation R.graph Y} {T : Host Y E}

theorem data (H : TreeList R.graph R.trees R.W) (hg : R.graph.Connected)
    (A : AnchorClasses R.graph R.anchor R.radius R.D P) (V : Tracks F T R.D U)
    (hb : 1 ≤ R.b) (hΔ : 1 ≤ R.Δ) (hw : 1 ≤ R.W) (hd : 1 ≤ R.D)
    (hu : Fintype.card U ≤ R.b) (hp : Fintype.card P ≤ 4*R.b)
    (he : Fintype.card E ≤ R.b)
    (hl : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd R.graph x y ≤ R.D) :
    R.sheet.Data F R.b := by
  have hn := Fintype.card_pos_iff.mpr hg.nonempty
  have hv := H.window hg A V (b := R.b) (Δ := R.Δ) (by exact_mod_cast hb)
    (by exact_mod_cast hΔ) (by exact_mod_cast hw) (by exact_mod_cast hd) R.radius_eq
    (by exact_mod_cast hu) (by exact_mod_cast hp) hl
  have heq : (R.sheet.K:ℝ) = loadBudget R.b R.Δ R.W R.D := by
    simpa only [sheet,Rat.cast_natCast] using R.budget_eq
  refine ⟨by exact_mod_cast he,by exact_mod_cast hb,?_,?_,
    fun i _ => ScaleTable.one_le _ hn i,ScaleTable.decreasing _ hn,H.anchor _ _,H.joined _ _,
    ScaleTable.large _ hn⟩
  · rw [heq]
    unfold loadBudget
    positivity
  · rw [heq]
    exact hv

end Scheme
end KiwiLean.R412.Routing

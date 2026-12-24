import KiwiLean.R418.CellularLabelled
import KiwiLean.R418.LabelledLimitReduction
import KiwiLean.R418.UnlabelledLimitReduction
import KiwiLean.R418.QuotientTrichotomy
import KiwiLean.R418.CountableTrace

/-! Simultaneous end-to-end *conditional* Cameron reduction in arbitrary degree. The
single remaining model-theoretic trichotomy is on arbitrary closed, countable, oligomorphic
actions and contains no growth assumption and no growth conclusion. It is not assumed as
a Lean axiom. Countable reduction, excluded alternatives, both genuine generating series,
and the growth-limit transfer are performed on the actual orbit coefficients. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
universe u
variable {α β : Type*}

theorem quotient_cellular_of_trichotomy {α : Type u} [Countable α] [Infinite α]
    (classification : CountableStructureTrichotomy.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) : QuotientCellularClassificationInput G :=
  fun inf _ finite=>quotient_cellular_from_finite_rate classification G oligo inf finite

/-- At the labelled companion, the hereditary generators themselves entail the entire
quotient EGF; this analytic fact is not assumed as another outside theorem. -/
theorem labelled_limit_from_cellular_quotient [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (c : QuotientCellularClassificationInput G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) := by
  apply labelled_limit_from_quotient_classification G oligo
  intro inf no finite
  exact (cellular_labelled_entire (c inf no finite)).2

/-- Simultaneous limits in arbitrary infinite degree. This reduces both global results to
the *same*, honest countable classification assertion, not an assumed quantitative palette
or an assumed convergence statement. -/
theorem cameron_limits_of_countable_structure_trichotomy {α : Type u} [Infinite α] [DecidableEq α]
    (classification : CountableStructureTrichotomy.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) ∧
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  obtain ⟨D,count,inf,K,fin,counts⟩ := countable_model_orbit_counts G oligo
  let : Countable D := count.to_subtype; let : Infinite D := inf.to_subtype
  have classK := quotient_cellular_of_trichotomy classification K fin
  have L : tupleOrbitSeq K D=tupleOrbitSeq G α := funext (fun n=>by simp only [tupleOrbitSeq,(counts n).1])
  have U : setOrbitSeq K D=setOrbitSeq G α := funext (fun n=>by simp only [setOrbitSeq,(counts n).2])
  rw [←L,←U]
  exact ⟨labelled_limit_from_cellular_quotient K fin classK,unlabelled_limit_from_quotient_classification K fin classK⟩

/-- The literal original codomains: the labelled limit lies in [0,∞] and the unlabelled
limit is at least one, not merely a formal liminf in a bounded interval. -/
theorem cameron_limits_in_stated_ranges_of_trichotomy {α : Type u} [Infinite α] [DecidableEq α]
    (classification : CountableStructureTrichotomy.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) :
    (∃A:ℝ≥0∞, Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) := by
  obtain ⟨hl,hu⟩ := cameron_limits_of_countable_structure_trichotomy classification G oligo
  refine ⟨⟨_,hl⟩,⟨_,actual_set_liminf_one_le G ?_,hu⟩⟩
  intro n
  let : Finite (TupleOrbits G α n) := oligo n
  exact set_orbits_finite_of_tuple_orbits n

#print axioms cameron_limits_of_countable_structure_trichotomy
#print axioms cameron_limits_in_stated_ranges_of_trichotomy
end KiwiLean.R418

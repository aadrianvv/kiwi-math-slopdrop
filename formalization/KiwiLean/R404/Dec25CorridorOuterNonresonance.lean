import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Normed.Group.Constructions

/-! No tangency exclusion is imposed on the guessed marked points.
For each prescribed positive outer radius, all but countably many
coarse scale factors simultaneously avoid tangency almost everywhere,
for *all* tuple lengths. This gets the order of the quantifiers in the
ranked conditional test, without a smoothness or density assumption
on the law of the pair distance. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open MeasureTheory Set
open scoped ENNReal

theorem outer_nonresonance {e:ℝ}(ep:0<e):
    ∃ Z:Set ℝ,Z.Countable ∧ ∀ γ∉Z,∀ k:ℕ,∀ᵐ y:Fin k→ℝ×ℝ,
      ∀ a b:Fin k, γ*dist (y a) (y b)≠e:=by
  let V:=Σ k:ℕ,Fin k×Fin k
  let A (v:V)(γ:ℝ):Set (Fin v.1→ℝ×ℝ):=
    {y|γ*dist (y v.2.1) (y v.2.2)=e}
  let Z (v:V):Set ℝ:={γ|0<volume (A v γ)}
  have co(v:V):(Z v).Countable:=by
    apply Measure.countable_meas_pos_of_disjoint_iUnion (μ:=volume) (As:=A v)
    · intro γ
      exact measurableSet_eq_fun
        (measurable_const.mul ((measurable_pi_apply v.2.1).dist (measurable_pi_apply v.2.2))) measurable_const
    intro γ κ ne
    apply disjoint_left.mpr
    intro y yy zz
    change γ*dist (y v.2.1) (y v.2.2)=e at yy
    change κ*dist (y v.2.1) (y v.2.2)=e at zz
    have d:dist (y v.2.1) (y v.2.2)≠0:=by
      intro eq
      rw [eq,mul_zero] at yy
      exact ep.ne' yy.symm
    exact ne (mul_right_cancel₀ d (yy.trans zz.symm))
  refine ⟨⋃v:V,Z v,countable_iUnion co,?_⟩
  intro γ out k
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  let v:V:=⟨k,a,b⟩
  have zero:volume (A v γ)=0:=le_antisymm (not_lt.mp (fun h=>out (mem_iUnion.mpr ⟨v,h⟩))) bot_le
  apply ae_iff.mpr
  simpa only [not_not] using zero

#print axioms outer_nonresonance
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


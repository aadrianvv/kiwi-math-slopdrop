module

public import KiwiLean.P5a.AllocationScoreDefs
public import KiwiLean.P5a.GraftLaw

/-!
# Contour probabilities for a truncated forest

Once a forest becomes extinct before the truncation boundary, every
vertex has sampled its children. The probability of the forest times
the probability of a positive sign for every root excursion is exactly
the probability of the contour word. Sampling additional generations
does not change the law of a score taken strictly above the boundary.
-/

@[expose] public section

namespace KiwiLean.P5a.Forest

open MeasureTheory

/-- For an extinct forest the geometric probabilities account for every
step of its contour except one initial sign choice per root. -/
theorem forestLaw_contour_mass (a m : ℕ) (f : List Tree) (hf : f.length = m)
    (he : generation a f = []) :
    (forestLaw (treeLaw a) m f).toReal * (1 / 2 : ℝ) ^ m =
      (1 / 2 : ℝ) ^ (contour f).length := by
  subst m
  induction f using contour.induct generalizing a with
  | case1 => simp [contour]
  | case2 cs ts hc ht =>
    cases a with
    | zero => simp [generation] at he
    | succ a =>
      rw [generation_cons, List.append_eq_nil_iff] at he
      rw [List.length_cons, forestLaw_apply_cons, treeLaw_apply_node, ENNReal.toReal_mul,
        ENNReal.toReal_mul, geometric_toReal, generationMass_one, contour, List.length_cons,
        List.length_append, List.length_cons]
      simp only [pow_add, ← hc a he.1, ← ht (a+1) he.2]
      ring

/-- The capped score up to depth `a` has the same distribution under
any deeper truncation. -/
theorem capped_deeper_law (B : ℝ) (a b m : ℕ) :
    (forestLaw (treeLaw (a+b)) m).map (capped B a) =
      (forestLaw (treeLaw a) m).map (capped B a) := by
  rw [← forestLaw_graft, PMF.map_bind]
  have he (f : List Tree) : capped B a ∘ graft a f = Function.const (List Tree) (capped B a f) := by
    funext g
    simp only [Function.comp_apply, Function.const_apply, capped, score_graft]
  simp only [PMF.map_comp, he, PMF.map_const]
  rfl

theorem expected_deeper (B : ℝ) (a b m : ℕ) :
    (∫ f, capped B a f ∂(forestLaw (treeLaw (a+b)) m).toMeasure) = expected B a m := by
  have hm := measurable_of_countable (capped B a)
  have hi (d : ℕ) :
      (∫ x, x ∂((forestLaw (treeLaw d) m).map (capped B a)).toMeasure) =
        ∫ f, capped B a f ∂(forestLaw (treeLaw d) m).toMeasure := by
    rw [← PMF.toMeasure_map _ _ hm]
    exact integral_map hm.aemeasurable (measurable_id.aestronglyMeasurable)
  rw [expected, ← hi, capped_deeper_law, hi]

end KiwiLean.P5a.Forest

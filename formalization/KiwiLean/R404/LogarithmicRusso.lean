import KiwiLean.R404.TriangularRectRusso
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Margulis–Russo with a logarithmic change of the bias variable.
Cauchy's mean value theorem produces a common intermediate parameter
for the pivotal sum and the reciprocal distance to the right endpoint. -/

noncomputable section
namespace KiwiLean.R404.Triangular.RectPivotal
open Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

private theorem finite_log_russo {α : Type*} [Fintype α] {S : Set (α → Bool)}
    (inc : IncreasingColors S) {u v : Icc (0:ℝ) 1} (uv : (u:ℝ) < (v:ℝ))
    {A : ℝ} (Ap : 0 < A) :
    ∃ p : Icc (0:ℝ) 1, (p:ℝ) ∈ Ioo (u:ℝ) (v:ℝ) ∧
      Real.log (1 + ((v:ℝ)-u)*A) *
        ((1 + ((v:ℝ)-p)*A) * ∑ i, (finiteColorLaw p).real (pivotal S i)) =
      ((finiteColorLaw v).real S - (finiteColorLaw u).real S) * A := by
  let f := fun t : ℝ => eventWeight (colorWeight t) S
  let f' := fun t : ℝ => ∑ i, eventWeight (colorWeight t) (pivotal S i)
  have russo (t : ℝ) : HasDerivAt f (f' t) t := hasDerivAt_eventWeight_russo S inc t
  let g := fun t : ℝ => -Real.log (1 + ((v:ℝ)-t)*A)
  let g' := fun t : ℝ => A/(1 + ((v:ℝ)-t)*A)
  have pos (t : ℝ) (le : t ≤ v) : 0 < 1 + ((v:ℝ)-t)*A :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr le) Ap.le)
  have dg (t : ℝ) (le : t ≤ v) : HasDerivAt g (g' t) t := by
    have j := ((((hasDerivAt_id' t).const_sub (v:ℝ)).mul_const A).const_add (1:ℝ))
    simpa [g,g',neg_div] using! (j.log (pos t le).ne').neg
  obtain ⟨t,ht,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' uv
    (fun z _ => (russo z).continuousAt.continuousWithinAt) (fun z _ => russo z)
    g g' (fun z hz => (dg z hz.2).continuousAt.continuousWithinAt) (fun z hz => dg z hz.2.le)
  let p : Icc (0:ℝ) 1 := ⟨t,u.2.1.trans ht.1.le,ht.2.le.trans v.2.2⟩
  refine ⟨p,ht,?_⟩
  simp only [finiteColorLaw_real_as_weight]
  change Real.log _ * ((1 + ((v:ℝ)-t)*A) * f' t) = (f v - f u) * A
  simp only [g,g',sub_self,zero_mul,add_zero,Real.log_one,neg_zero,zero_sub,neg_neg,
    ← mul_div_assoc] at eq
  rw [eq_div_iff (pos _ ht.2.le).ne'] at eq
  exact (by ring : _ = Real.log (1 + ((v:ℝ)-u)*A) * f' t * (1 + ((v:ℝ)-t)*A)).trans eq

theorem rect_log_russo (w h : ℕ) {u v : Icc (0:ℝ) 1} (uv : (u:ℝ) < (v:ℝ))
    {A : ℝ} (Ap : 0 < A) :
    let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
    ∃ p : Icc (0:ℝ) 1, (p:ℝ) ∈ Ioo (u:ℝ) (v:ℝ) ∧
      Real.log (1 + ((v:ℝ)-u)*A) *
        ((1 + ((v:ℝ)-p)*A) *
          ∑ i : axisRectangle 0 0 w h, rectPivotalProbability p w h i.val) =
      ((siteLaw v).real (horizontalRect 0 0 w h) - (siteLaw u).real (horizontalRect 0 0 w h)) * A := by
  let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
  obtain ⟨p,hp,H⟩ := finite_log_russo (rectRussoEvent_increasing w h) uv Ap
  refine ⟨p,hp,?_⟩
  simp only [rectPivotalProbability_eq_finite,rectProb_eq_finite]
  exact H

#print axioms rect_log_russo
end KiwiLean.R404.Triangular.RectPivotal

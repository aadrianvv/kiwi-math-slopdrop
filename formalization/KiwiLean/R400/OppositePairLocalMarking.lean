import KiwiLean.R400.LocalPunctureMarking
import KiwiLean.R400.OppositePairContour

/-!
# R400: the two lobes of the actual outer contour have the local marks

The outer contour splits into two loops at the same original point
zero. Shrink each tangent lobe around its own puncture, rotating the
right lobe to the usual local starting angle. Then apply the actual
local analytic marking. This preserves both the based product and
the individual free classes without identifying their connectors.
-/

namespace KiwiLean.R400.OppositePairLocalMarking

open Complex Set unitInterval
open scoped Topology
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open LambdaCuspHomotopy MarkedWordWinding LocalPunctureCircle LocalPunctureMarking
open OppositePairContour

noncomputable section

def lobeCenter (a : ℝ) (right : Bool) : ℂ := if right then (a : ℂ) else -(a : ℂ)

private theorem lobeCenter_norm {a : ℝ} (ha : 0 < a) (right : Bool) :
    ‖lobeCenter a right‖ = a := by
  cases right <;> simp [lobeCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]

/-- A circle of positive radius ≤ a about either mark is contained in
the source, since the other mark is at distance 2a. -/
private theorem centered_mem {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1) (rp : 0 < r) (ra : r ≤ a)
    (right : Bool) {v : ℂ} (unit : ‖v‖ = 1) :
    ‖lobeCenter a right + (r : ℂ) * v‖ < 1 ∧
      lobeCenter a right + (r : ℂ) * v ≠ -(a : ℂ) ∧
      lobeCenter a right + (r : ℂ) * v ≠ (a : ℂ) := by
  let c := lobeCenter a right
  have normC : ‖c‖ = a := lobeCenter_norm ha right
  have normOffset : ‖(r : ℂ) * v‖ = r := by
    rw [norm_mul, unit, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp]
  have bound : ‖c + (r : ℂ) * v‖ < 1 := by
    have tri := norm_add_le c ((r : ℂ) * v)
    rw [normC, normOffset] at tri
    linarith only [tri, ra, fit]
  have notCenter : c + (r : ℂ) * v ≠ c := by
    intro hit
    have zero : (r : ℂ) * v = 0 := by linear_combination hit
    rw [zero, norm_zero] at normOffset
    exact rp.ne' normOffset.symm
  have notOther : c + (r : ℂ) * v ≠ -c := by
    intro hit
    have offset : (r : ℂ) * v = -(2 : ℂ) * c := by linear_combination hit
    have two : ‖-(2 : ℂ)‖ = 2 := by norm_num
    have e := congrArg (fun z : ℂ => ‖z‖) offset
    rw [normOffset, norm_mul, two, normC] at e
    linarith only [e, ra, ha]
  refine ⟨bound, ?_, ?_⟩
  · cases right
    · exact notCenter
    · exact notOther
  · cases right
    · simpa [c, lobeCenter] using notOther
    · exact notCenter

private def slide (a r : ℝ) (s : I) : ℝ :=
  (1-(s : ℝ))*a + (s : ℝ)*r

private theorem slide_bounds {a r : ℝ} (rp : 0 < r) (ra : r ≤ a) (s : I) :
    0 < slide a r s ∧ slide a r s ≤ a := by
  have l := mul_le_mul_of_nonneg_left ra (sub_nonneg.mpr s.2.2)
  have h := mul_le_mul_of_nonneg_left ra s.2.1
  have lower : r ≤ slide a r s := by dsimp only [slide]; linarith only [l]
  exact ⟨rp.trans_le lower, by dsimp only [slide]; linarith only [h]⟩

private def lobePhase (right : Bool) (s : I) : ℂ :=
  if right then -(spin Real.pi s) else 1

private theorem lobePhase_continuous (right : Bool) : Continuous (lobePhase right) := by
  cases right
  · exact continuous_const
  · exact (spin_continuous Real.pi).neg

private theorem lobePhase_norm (right : Bool) (s : I) : ‖lobePhase right s‖ = 1 := by
  cases right <;> simp [lobePhase, spin_norm]

/-- Shrink toward an ordinary local positive circle. The right lobe's
initial phase is −1; rotating to phase 1 preserves its orientation. -/
def slideSquare {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1) (rp : 0 < r) (ra : r ≤ a)
    (right : Bool) : C(I × I, Source a) := by
  let Q := fun p : I × I => lobePhase right p.1 * positiveTurn p.2
  have unit (p : I × I) : ‖Q p‖ = 1 := by simp [Q, lobePhase_norm, positiveTurn_norm]
  refine ⟨fun p => ⟨lobeCenter a right + (slide a r p.1 : ℂ) * Q p,
    centered_mem ha fit (slide_bounds rp ra p.1).1 (slide_bounds rp ra p.1).2 right (unit p)⟩, ?_⟩
  apply Continuous.subtype_mk
  have t : Continuous (fun p : I × I => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have radius : Continuous (fun p : I × I => slide a r p.1) :=
    ((continuous_const.sub t).mul continuous_const).add (t.mul continuous_const)
  have direction : Continuous Q := ((lobePhase_continuous right).comp continuous_fst).mul
    (positiveTurn_continuous.comp continuous_snd)
  exact continuous_const.add ((Complex.continuous_ofReal.comp radius).mul direction)

private theorem slideSquare_closed {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1) (rp : 0 < r) (ra : r ≤ a)
    (right : Bool) (s : I) : slideSquare ha fit rp ra right (s,0) = slideSquare ha fit rp ra right (s,1) := by
  apply Subtype.ext
  change lobeCenter a right + (slide a r s : ℂ) * (lobePhase right s * positiveTurn 0) =
    lobeCenter a right + (slide a r s : ℂ) * (lobePhase right s * positiveTurn 1)
  rw [positiveTurn_zero, positiveTurn_one]

def localBase {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1) (rp : 0 < r) (ra : r ≤ a)
    (right : Bool) : Source a :=
  slideSquare ha fit rp ra right (1,0)

def localLobe {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1) (rp : 0 < r) (ra : r ≤ a) (right : Bool) :
    Path (localBase ha fit rp ra right) (localBase ha fit rp ra right) :=
  squareLoop (slideSquare ha fit rp ra right) (slideSquare_closed ha fit rp ra right) 1

theorem localLobe_read {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1) (rp : 0 < r) (ra : r ≤ a)
    (right : Bool) (u : I) :
    (localLobe ha fit rp ra right u : ℂ) = sourceCircle (lobeCenter a right) r u := by
  change lobeCenter a right + (slide a r 1 : ℂ) * (lobePhase right 1 * positiveTurn u) = _
  cases right <;> simp [lobePhase, slide, sourceCircle, spin_one_pi]

def tangentLobe {a : ℝ} (ha : 0 < a) (fit : 2*a < 1) (right : Bool) : Path (origin ha) (origin ha) :=
  if right then rightLobe ha fit else leftLobe ha fit

def tangent_free_local {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1) (rp : 0 < r) (ra : r ≤ a) (right : Bool) :
    ClosedLoopHomotopy (tangentLobe ha fit right) (localLobe ha fit rp ra right) := by
  refine closedLoopHomotopyFromSquare (slideSquare ha fit rp ra right) ?_ (fun _ => rfl)
    (slideSquare_closed ha fit rp ra right)
  intro u
  apply Subtype.ext
  change lobeCenter a right + (slide a r 0 : ℂ) * (lobePhase right 0 * positiveTurn u) = _
  cases right
  · simp [lobeCenter, slide, lobePhase, tangentLobe, leftLobe_read]
  · simp [lobeCenter, slide, lobePhase, tangentLobe, rightLobe_read, spin_zero, sub_eq_add_neg, mul_neg]

private theorem marked_mapped_lobe {a r : ℝ} (ha : 0 < a) (fit : 2*a < 1)
    (rp : 0 < r) (ra : r ≤ a) (right : Bool) {f : ℂ → ℂ} (F : C(Source a, PuncturedPlane))
    (reads : ∀ z : Source a, (F z : ℂ) = f z) {x : PuncturedPlane} {p : Path x x}
    (actual : ∀ u : I, (p u : ℂ) = f (sourceCircle (lobeCenter a right) r u))
    {y : ℝ} {hy : 1 ≤ y} {w : Word}
    (mark : ClosedLoopHomotopy (wordLoop y hy w) p) :
    Nonempty (ClosedLoopHomotopy (wordLoop y hy w) ((tangentLobe ha fit right).map F.continuous)) := by
  let small := localLobe ha fit rp ra right
  have samePath (u : I) : p u = (small.map F.continuous) u := by
    apply Subtype.ext
    change (p u : ℂ) = (F (small u) : ℂ)
    rw [reads, actual, localLobe_read]
  let localMark : ClosedLoopHomotopy (wordLoop y hy w) (small.map F.continuous) :=
    closedLoopHomotopyFromSquare mark.toContinuousMap mark.apply_zero
      (fun u => (mark.apply_one u).trans (samePath u)) mark.prop
  let H := tangent_free_local ha fit rp ra right
  let moving : ClosedLoopHomotopy ((tangentLobe ha fit right).map F.continuous) (small.map F.continuous) :=
    closedLoopHomotopyFromSquare (F.comp H.toContinuousMap) (fun u => congrArg F (H.apply_zero u))
      (fun u => congrArg F (H.apply_one u)) (fun s => congrArg F (H.prop s))
  exact ⟨localMark.trans moving.symm⟩

private theorem small_radius {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ r ≤ a ∧ r < e := by
  have pos := lt_min ha he
  exact ⟨min a e/2, by positivity,
    (half_lt_self pos).le.trans (min_le_left _ _),
    (half_lt_self pos).trans_le (min_le_right _ _)⟩

/-- The actual function on the unit disk restricts to the punctured
source as soon as its only zero and one locations are the given marks. -/
def puncturedSourceMap {a : ℝ} (f : ℂ → ℂ)
    (continuous : ContinuousOn f {z : ℂ | ‖z‖ < 1})
    (zeros : ∀ z : ℂ, ‖z‖ < 1 → f z = 0 → z = -(a : ℂ))
    (ones : ∀ z : ℂ, ‖z‖ < 1 → f z = 1 → z = (a : ℂ)) : C(Source a, PuncturedPlane) :=
  ⟨fun z => ⟨f z, fun eq => z.2.2.1 (zeros z z.2.1 eq), fun eq => z.2.2.2 (ones z z.2.1 eq)⟩,
    (continuous.comp_continuous continuous_subtype_val (fun z => z.2.1)).subtype_mk _⟩

theorem puncturedSourceMap_read {a : ℝ} (f : ℂ → ℂ)
    (continuous : ContinuousOn f {z : ℂ | ‖z‖ < 1})
    (zeros : ∀ z : ℂ, ‖z‖ < 1 → f z = 0 → z = -(a : ℂ))
    (ones : ∀ z : ℂ, ‖z‖ < 1 → f z = 1 → z = (a : ℂ)) (z : Source a) :
    (puncturedSourceMap f continuous zeros ones z : ℂ) = f z := rfl

/-- Assemble the genuine common-based lobe product and both exact
local free markings. This is the two-puncture topological input;
conjugacy of the *pair* is not inferred from the individual classes. -/
theorem actual_outer_and_marked_lobes {a R : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (outside : a < R) (hr : R < 1) (fit : 2*a < 1)
    (F : C(Source a, PuncturedPlane)) (reads : ∀ z : Source a, (F z : ℂ) = f z)
    (leftAnalytic : AnalyticAt ℂ f (-(a : ℂ))) (rightAnalytic : AnalyticAt ℂ f (a : ℂ))
    {m n : ℕ} (mp : 0 < m) (np : 0 < n)
    (leftOrder : analyticOrderAt f (-(a : ℂ)) = (m : ℕ∞))
    (rightOrder : analyticOrderAt (fun z => f z - 1) (a : ℂ) = (n : ℕ∞))
    (y : ℝ) (hy : 1 ≤ y) (ctl : highControl y (zero_lt_one.trans_le hy)) :
    let l := (leftLobe ha fit).map F.continuous
    let r := (rightLobe ha fit).map F.continuous
    Nonempty (ClosedLoopHomotopy ((positiveOuterLoop ha outside hr).map F.continuous) (l.trans r)) ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy (List.replicate m Letter.A)) l) ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy (List.replicate n Letter.B)) r) := by
  refine ⟨⟨map_outer_free_based_lobes ha outside hr fit F⟩, ?_, ?_⟩
  · obtain ⟨eps, epsPos, each⟩ := analytic_zero_has_marked_A_loop leftAnalytic mp leftOrder y hy ctl
    obtain ⟨r, rp, ra, re⟩ := small_radius ha epsPos
    obtain ⟨_, _, seen, _, ⟨mark⟩⟩ := each r rp re
    exact marked_mapped_lobe ha fit rp ra false F reads seen mark
  · obtain ⟨eps, epsPos, each⟩ := analytic_one_has_marked_B_loop rightAnalytic np rightOrder y hy ctl
    obtain ⟨r, rp, ra, re⟩ := small_radius ha epsPos
    obtain ⟨_, _, seen, _, ⟨mark⟩⟩ := each r rp re
    exact marked_mapped_lobe ha fit rp ra true F reads seen mark

end
end KiwiLean.R400.OppositePairLocalMarking

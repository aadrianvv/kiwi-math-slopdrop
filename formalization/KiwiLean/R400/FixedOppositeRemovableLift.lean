module

public import KiwiLean.R400.FixedOppositeSchwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Separation.Basic

@[expose] public section

/-!
# Removal of the two source punctures in the fixed-count comparison

A holomorphic lift into the twice-punctured unit disk is bounded.
Removing both punctures first gives a closed-disk-valued analytic map.
If it touched the unit circle in the interior it would be constant by
maximum modulus, contrary to its strictly smaller value at the origin.
Continuity of the comparison map then identifies the images of the two
filled-in marks by its actual zero and one fibres.
-/

namespace KiwiLean.R400.FixedOppositeRemovableLift

open Complex Metric Set Filter Function
open scoped Topology

abbrev unitDisk : Set ℂ := ball 0 1

/-- The ambient set underlying the twice-punctured source subtype. -/
def puncturedOpposite (a : ℝ) : Set ℂ :=
  (unitDisk \ {-(a : ℂ)}) \ {(a : ℂ)}

theorem mem_puncturedOpposite {a : ℝ} {z : ℂ} :
    z ∈ puncturedOpposite a ↔ ‖z‖ < 1 ∧ z ≠ -(a : ℂ) ∧ z ≠ (a : ℂ) := by
  simp only [puncturedOpposite, Set.mem_sdiff, mem_singleton_iff, mem_ball_zero_iff, and_assoc]

private theorem opposite_origin {a : ℝ} (ha : 0 < a) : 0 ∈ puncturedOpposite a := by
  have nz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [mem_puncturedOpposite]
  exact ⟨by simp, (neg_ne_zero.mpr nz).symm, nz.symm⟩

private theorem opposite_in_unit {a : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) :
    -(a : ℂ) ∈ unitDisk ∧ (a : ℂ) ∈ unitDisk := by
  simp only [unitDisk, mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg a0, and_self]
  exact a1

private theorem unit_subset_closure_opposite (a : ℝ) : unitDisk ⊆ closure (puncturedOpposite a) := by
  have dense : Dense (({-(a : ℂ)} : Set ℂ)ᶜ \ {(a : ℂ)}) :=
    (dense_compl_singleton _).sdiff_singleton _
  have sub := dense.open_subset_closure_inter (s := ({-(a : ℂ)} : Set ℂ)ᶜ \ {(a : ℂ)})
    (t := unitDisk) isOpen_ball
  apply sub.trans
  apply closure_mono
  intro z hz
  exact ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩

/-- Remove one puncture without losing the uniform closed unit-disk bound. -/
private theorem remove_one {s : Set ℂ} {c : ℂ} {lift : ℂ → ℂ}
    (hs : IsOpen s) (hc : c ∈ s)
    (hd : DifferentiableOn ℂ lift (s \ {c}))
    (hm : MapsTo lift (s \ {c}) (closedBall 0 1)) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ s ∧ MapsTo ψ s (closedBall 0 1) ∧ EqOn ψ lift (s \ {c}) := by
  classical
  let L := limUnder (𝓝[≠] c) lift
  let ψ := update lift c L
  have bound : BddAbove (norm ∘ lift '' (s \ {c})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.mp (hm hz)
  have diff : DifferentiableOn ℂ ψ s :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (hs.mem_nhds hc) hd bound
  have limit : Tendsto lift (𝓝[≠] c) (𝓝 L) :=
    continuousAt_update_same.mp (diff.continuousOn.continuousAt (hs.mem_nhds hc))
  have limitBound : L ∈ closedBall (0 : ℂ) 1 := by
    apply isClosed_closedBall.mem_of_tendsto limit
    have near : s \ {c} ∈ 𝓝[≠] c := sdiff_mem_nhdsWithin_compl (hs.mem_nhds hc) {c}
    exact Filter.mem_of_superset near (fun z hz => hm hz)
  have same : EqOn ψ lift (s \ {c}) :=
    fun z hz => update_of_ne (fun e => hz.2 (mem_singleton_iff.mpr e)) _ _
  refine ⟨ψ, diff, ?_, same⟩
  intro z hz
  by_cases eq : z = c
  · subst z
    simpa only [ψ, update_self] using limitBound
  · rw [same ⟨hz, fun ez => eq (mem_singleton_iff.mp ez)⟩]
    exact hm ⟨hz, fun ez => eq (mem_singleton_iff.mp ez)⟩

/-- An actual holomorphic lift on the twice-punctured disk extends to an
actual self-map of the open disk. Values at the missing marks are not assumed. -/
theorem exists_disk_extension {a : ℝ} {lift : ℂ → ℂ}
    (a0 : 0 < a) (a1 : a < 1)
    (analytic : DifferentiableOn ℂ lift (puncturedOpposite a))
    (bounded : MapsTo lift (puncturedOpposite a) unitDisk) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ unitDisk ∧ MapsTo ψ unitDisk unitDisk ∧
      EqOn ψ lift (puncturedOpposite a) := by
  have marks := opposite_in_unit a0.le a1
  have distinct : (a : ℂ) ≠ -(a : ℂ) := by
    intro e
    have eq := congrArg Complex.re e
    simp only [Complex.neg_re, Complex.ofReal_re] at eq
    linarith only [eq, a0]
  have openOne : IsOpen (unitDisk \ {-(a : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
  have inOne : (a : ℂ) ∈ unitDisk \ {-(a : ℂ)} := ⟨marks.2, fun h => distinct (mem_singleton_iff.mp h)⟩
  obtain ⟨lift₁, diff₁, bound₁, agree₁⟩ := remove_one openOne inOne analytic
    (bounded.mono_right ball_subset_closedBall)
  obtain ⟨ψ, diff, bound, agree₂⟩ := remove_one isOpen_ball marks.1 diff₁ bound₁
  have agree : EqOn ψ lift (puncturedOpposite a) :=
    (agree₂.mono sdiff_subset).trans agree₁
  refine ⟨ψ, diff, ?_, agree⟩
  intro z hz
  rw [mem_ball_zero_iff]
  by_contra! bad
  have max : IsMaxOn (norm ∘ ψ) unitDisk z := isMaxOn_iff.mpr fun w hw =>
    (mem_closedBall_zero_iff.mp (bound hw)).trans bad
  have eq := Complex.eq_const_of_exists_max diff hz max
    (show (0 : ℂ) ∈ unitDisk from mem_ball_self zero_lt_one)
  change ψ 0 = ψ z at eq
  have strict := mem_ball_zero_iff.mp (bounded (opposite_origin a0))
  rw [← agree (opposite_origin a0), eq] at strict
  exact (not_lt_of_ge bad) strict

/-- BE's analytic subordination step, after a true punctured-disk lift
has been supplied. No filled-in mark or analytic continuation is a premise.
The normalized comparison function has just the indicated zero and one
fibres. At equality the original centered map equals it on the full disk. -/
theorem comparison_and_rigidity_of_lift {a μ : ℝ} {f h lift : ℂ → ℂ}
    (a0 : 0 < a) (a1 : a < 1) (μ0 : 0 ≤ μ)
    (fCont : ContinuousOn f unitDisk) (hCont : ContinuousOn h unitDisk)
    (zero : f (-(a : ℂ)) = 0) (one : f (a : ℂ) = 1)
    (hZero : ∀ z ∈ unitDisk, h z = 0 → z = -(μ : ℂ))
    (hOne : ∀ z ∈ unitDisk, h z = 1 → z = (μ : ℂ))
    (liftDiff : DifferentiableOn ℂ lift (puncturedOpposite a))
    (liftBound : MapsTo lift (puncturedOpposite a) unitDisk)
    (liftEq : EqOn (h ∘ lift) f (puncturedOpposite a)) :
    μ ≤ a ∧ (μ = a → EqOn f h unitDisk) := by
  obtain ⟨ψ, ψDiff, ψBound, same⟩ := exists_disk_extension a0 a1 liftDiff liftBound
  have inner : EqOn (h ∘ ψ) f (puncturedOpposite a) := by
    intro z hz
    simpa only [Function.comp_apply, same hz] using liftEq hz
  have all : EqOn (h ∘ ψ) f unitDisk :=
    inner.of_subset_closure (hCont.comp ψDiff.continuousOn ψBound) fCont (sdiff_subset.trans sdiff_subset)
      (unit_subset_closure_opposite a)
  have marks := opposite_in_unit a0.le a1
  have negative := hZero _ (ψBound marks.1) ((all marks.1).trans zero)
  have positive := hOne _ (ψBound marks.2) ((all marks.2).trans one)
  obtain ⟨less, equality⟩ := FixedOppositeSchwarz.le_and_eqOn_id_of_opposite_marks
    a0 a1 μ0 ψDiff (ψBound.mono_right ball_subset_closedBall) negative positive
  refine ⟨less, fun eq z hz => ?_⟩
  have q : ψ z = z := equality eq hz
  simpa only [Function.comp_apply, q] using (all hz).symm

end KiwiLean.R400.FixedOppositeRemovableLift

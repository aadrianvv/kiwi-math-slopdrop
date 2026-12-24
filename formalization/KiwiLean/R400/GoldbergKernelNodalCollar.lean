import KiwiLean.R400.GoldbergKernelDivisor
import KiwiLean.R400.MeromorphicNodalFactorization
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# R400: the actual Goldberg kernel has a log–nodal factorization on a collar

Once the central circle is known to be zero-free and all marked points
are inside it, the finite divisor on a compact outer disk cannot
accumulate at that circle. Choose a slightly larger disk with no new
divisor points. The analytic logarithm on that disk then has the required
circle identity and the required germs at the poles.
-/

open Filter Set Polynomial Metric
open scoped Topology

namespace KiwiLean.R400

/-- A finite divisor that misses the central circle has no points in
some outward collar of that circle. The outer closed disk supplies
finiteness, not a uniform numerical gap. -/
theorem exists_divisor_free_outer_collar {M : ℂ → ℂ} (center : ℂ) {radius outer : ℝ}
    (outerRadius : radius < outer) (meromorphic : MeromorphicOn M (closedBall center outer))
    (regularOnCircle : ∀ z ∈ sphere center radius, AnalyticAt ℂ M z ∧ M z ≠ 0) :
    ∃ r : ℝ, radius < r ∧ r < outer ∧
      (MeromorphicOn.divisor M (ball center r)).support ⊆ ball center radius := by
  let D := MeromorphicOn.divisor M (closedBall center outer)
  let radial := (fun z : ℂ => dist z center) '' D.support
  have finite : radial.Finite :=
    (D.finiteSupport (isCompact_closedBall center outer)).image _
  have noCentralRadius : radius ∉ radial := by
    rintro ⟨z, zSupport, atRadius⟩
    have ⟨analytic, nonzero⟩ := regularOnCircle z (mem_sphere.mpr atRadius)
    have inOuter := D.supportWithinDomain zSupport
    have ordinaryOrder : meromorphicOrderAt M z = 0 := by
      rw [analytic.meromorphicOrderAt_eq, analytic.analyticOrderAt_eq_zero.mpr nonzero]
      simp
    exact zSupport (show D z = 0 by
      simp [D, MeromorphicOn.divisor_apply meromorphic inOuter, ordinaryOrder])
  obtain ⟨ε, εPositive, εBall⟩ :=
    Metric.isOpen_iff.1 finite.isClosed.isOpen_compl radius noCentralRadius
  let r := radius + min ε (outer - radius) / 2
  have minPositive : 0 < min ε (outer - radius) := lt_min εPositive (sub_pos.mpr outerRadius)
  have minLeOuter : min ε (outer - radius) ≤ outer - radius := min_le_right _ _
  have minLeε : min ε (outer - radius) ≤ ε := min_le_left _ _
  have innerLt : radius < r := by dsimp [r]; linarith
  have outerLt : r < outer := by dsimp [r]; linarith
  have collarLtε : r - radius < ε := by dsimp [r]; linarith
  have meromorphicSmall : MeromorphicOn M (ball center r) := by
    intro z zIn
    exact meromorphic z (mem_closedBall.mpr ((mem_ball.mp zIn).trans outerLt).le)
  refine ⟨r, innerLt, outerLt, ?_⟩
  intro z zSupport
  have inSmall := (MeromorphicOn.divisor M (ball center r)).supportWithinDomain zSupport
  have inOuter := mem_closedBall.mpr ((mem_ball.mp inSmall).trans outerLt).le
  have sameOrder : D z = MeromorphicOn.divisor M (ball center r) z := by
    dsimp [D]
    rw [MeromorphicOn.divisor_apply meromorphic inOuter,
      MeromorphicOn.divisor_apply meromorphicSmall inSmall]
  have inBigSupport : z ∈ D.support := by
    intro zero
    apply zSupport
    exact sameOrder.symm.trans zero
  by_contra outside
  have centralLe : radius ≤ dist z center :=
    le_of_not_gt (fun closer => outside (mem_ball.mpr closer))
  have inRadialBall : dist z center ∈ ball radius ε := by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr centralLe)]
    exact (sub_lt_sub_right (mem_ball.mp inSmall) radius).trans collarLtε
  exact (εBall inRadialBall) ⟨z, inBigSupport, rfl⟩

/-- For the literal M from a holomorphic f, produce the §4 quotient on
a disk containing the central circle. The zero-free circle is an honest
input from the earlier analytic estimates; neither that estimate nor
the Goldberg extremal result is claimed by this factorization. -/
theorem exists_goldbergKernel_log_nodal_on_collar {f : ℂ → ℂ} {radius outer : ℝ}
    (radiusPositive : 0 < radius) (outerRadius : radius < outer)
    (analytic : AnalyticOnNhd ℂ f (closedBall 0 outer))
    (nonconstant : ∃ x ∈ ball (0 : ℂ) radius, ∃ y ∈ ball (0 : ℂ) radius, f x ≠ f y)
    (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ closedBall (0 : ℂ) outer ∧ (f a = 0 ∨ f a = 1))
    (marksInside : ∀ a ∈ marks, a ∈ ball (0 : ℂ) radius)
    (noZeroOnCircle : ∀ a ∈ sphere (0 : ℂ) radius, goldbergKernel f a ≠ 0) :
    ∃ r : ℝ, radius < r ∧ r < outer ∧
      ∃ finite : (MeromorphicOn.divisor (goldbergKernel f) (ball 0 r)).support.Finite,
      ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball 0 r) ∧
        let roots := positiveDivisorRoots finite.toFinset
          (MeromorphicOn.divisor (goldbergKernel f) (ball 0 r))
        let factor := simplePoleNodalFactor (fun z => Complex.exp (L z))
          (Lagrange.nodal roots Sigma.fst) marks
        (∀ i ∈ roots, i.1 ∈ ball 0 radius) ∧
        (∀ z ∈ ball 0 r, goldbergKernel f =ᶠ[𝓝[≠] z] factor) ∧
        (∀ z ∈ sphere 0 radius, goldbergKernel f z = factor z) ∧
        ∀ a ∈ marks, Tendsto (fun z => (z - a) * goldbergKernel f z) (𝓝[≠] a)
          (𝓝 (goldbergSignedMultiplicity f a : ℂ)) := by
  have analyticMOutsideMark {a : ℂ} (aIn : a ∈ closedBall 0 outer) (notMark : a ∉ marks) :
      AnalyticAt ℂ (goldbergKernel f) a := by
    apply goldbergKernel_analyticAt_of_ne_zero_one (analytic a aIn)
    · exact fun zero => notMark ((marksExactly a).2 ⟨aIn, .inl zero⟩)
    · exact fun one => notMark ((marksExactly a).2 ⟨aIn, .inr one⟩)
  have circleAvoidsMarks (z : ℂ) (onCircle : z ∈ sphere 0 radius) : z ∉ marks := by
    intro marked
    exact (ne_of_lt (mem_ball.mp (marksInside z marked))) (mem_sphere.mp onCircle)
  have regularOnCircle (z : ℂ) (onCircle : z ∈ sphere 0 radius) :
      AnalyticAt ℂ (goldbergKernel f) z ∧ goldbergKernel f z ≠ 0 := by
    have inOuter : z ∈ closedBall 0 outer := mem_closedBall.mpr
      ((mem_sphere.mp onCircle).le.trans outerRadius.le)
    exact ⟨analyticMOutsideMark inOuter (circleAvoidsMarks z onCircle),
      noZeroOnCircle z onCircle⟩
  have meromorphicOuter : MeromorphicOn (goldbergKernel f) (closedBall 0 outer) :=
    fun z zIn => goldbergKernel_meromorphicAt (analytic z zIn)
  obtain ⟨r, radiusLt, outerLt, supportInside⟩ :=
    exists_divisor_free_outer_collar 0 outerRadius meromorphicOuter regularOnCircle
  have smallInsideOuter : ball (0 : ℂ) r ⊆ closedBall 0 outer :=
    fun _ inSmall => mem_closedBall.mpr ((mem_ball.mp inSmall).trans outerLt).le
  have innerInsideSmall : ball (0 : ℂ) radius ⊆ ball 0 r :=
    fun _ inInner => mem_ball.mpr ((mem_ball.mp inInner).trans radiusLt)
  have analyticSmall : AnalyticOnNhd ℂ f (ball 0 r) :=
    fun z zIn => analytic z (smallInsideOuter zIn)
  have nonconstantSmall : ∃ x ∈ ball (0 : ℂ) r, ∃ y ∈ ball (0 : ℂ) r, f x ≠ f y := by
    obtain ⟨x, xIn, y, yIn, different⟩ := nonconstant
    exact ⟨x, innerInsideSmall xIn, y, innerInsideSmall yIn, different⟩
  have marksExactlySmall (a : ℂ) : a ∈ marks ↔ a ∈ ball 0 r ∧ (f a = 0 ∨ f a = 1) := by
    constructor
    · intro marked
      exact ⟨innerInsideSmall (marksInside a marked), ((marksExactly a).1 marked).2⟩
    · rintro ⟨inside, value⟩
      exact (marksExactly a).2 ⟨smallInsideOuter inside, value⟩
  obtain ⟨meromorphic, finiteOrder, simple, noOtherPoles, residues⟩ :=
    goldbergKernel_divisor_data isOpen_ball (convex_ball 0 r).isPreconnected
      analyticSmall nonconstantSmall marks marksExactlySmall
  have finite : (MeromorphicOn.divisor (goldbergKernel f) (ball 0 r)).support.Finite :=
    meromorphicOuter.divisor_support_finite_of_subset (isCompact_closedBall 0 outer)
      smallInsideOuter
  obtain ⟨L, analyticL, factorization⟩ :=
    exists_log_simplePoleNodal isOpen_ball (convex_ball 0 r)
      ⟨0, mem_ball_self (radiusPositive.trans radiusLt)⟩
      meromorphic finiteOrder finite marks simple noOtherPoles
  dsimp only at factorization
  obtain ⟨_, punctured, pointwise⟩ := factorization
  refine ⟨r, radiusLt, outerLt, finite, L, analyticL, ?_⟩
  dsimp only
  refine ⟨?_, punctured, ?_, residues⟩
  · intro i copied
    exact supportInside (finite.mem_toFinset.mp (mem_positiveDivisorRoots.mp copied))
  · intro z onCircle
    have inSmall : z ∈ ball 0 r := mem_ball.mpr ((mem_sphere.mp onCircle).trans_lt radiusLt)
    exact pointwise z inSmall (circleAvoidsMarks z onCircle)
      (regularOnCircle z onCircle).1.continuousAt

end KiwiLean.R400

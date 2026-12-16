module

public import KiwiLean.R402.GenericChartRoot
public import KiwiLean.R402.LocalizedFormalChart
public import KiwiLean.R402.FiniteRootGuards
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The determinant direction at an actual specialized root

Generic nonvanishing can be sent through a common principal open
as a Bézout guard, rather than by assuming that the selected fibre
is generic. A divisibility guard transports the actual primitive
root equation to the same formal lift of the localized factor.
Its ordinary-root derivative and one transverse numerator are
nonzero at the closed root by the other guards. The coefficient
chain law then computes the actual closed-fibre determinant vector.
-/

namespace KiwiLean.R402.SpecializedRootSlope

open MvPolynomial
open R402.GrassmannianSquareZero R402.DominantRootDifferential
open R402.GenericChartRoot R402.LocalizedFormalChart R402.FiniteRootGuards
open R402.FormalRootMotion R402.FormalChartSlope R402.MixedJetDifferential

noncomputable section

variable {K : Type*} [Field K]

/-- Transverse numerators in the two chart rows before dividing
by the ordinary root slope. The sign of the second row is
introduced by the determinant direction, not by this definition. -/
def transverseNumerator (p : Ring5 K) (firstRow : Bool) : Ring5 K :=
  if firstRow then pderiv 3 p - X 0 * pderiv 1 p else pderiv 4 p - X 0 * pderiv 2 p

/-- The three polynomial guards actually supplied by a separable
irreducible generic factor with a dominant point map. -/
theorem generic_guards [CharZero K] (g : Polynomial (FunctionField K)) [Fact (Irreducible g)]
    (dominant : Function.Injective ((((value g).comp toChart).comp (rename pointIndex)) :
      MvPolynomial (Fin 3) K →ₐ[K] AdjoinRoot g)) :
    (g ∣ (chartSplit (equation g)).map (algebraMap (ChartCoeffs K) (FunctionField K))) ∧
    IsCoprime g ((chartSplit (pderiv 0 (equation g))).map (algebraMap (ChartCoeffs K) (FunctionField K))) ∧
    ∃ row : Bool, IsCoprime g ((chartSplit (transverseNumerator (equation g) row)).map
      (algebraMap (ChartCoeffs K) (FunctionField K))) := by
  let : CharZero (FunctionField K) := Algebra.charZero_of_charZero K _
  let irreducible := (Fact.out : Irreducible g)
  have avoid (p : Ring5 K) (nonzero : value g p ≠ 0) :
      IsCoprime g ((chartSplit p).map (algebraMap (ChartCoeffs K) (FunctionField K))) := by
    apply irreducible.coprime_iff_not_dvd.mpr
    intro divides
    exact nonzero ((AdjoinRoot.mk_eq_zero (f:=g)).2 divides)
  refine ⟨(AdjoinRoot.mk_eq_zero (f:=g)).1
    ((equation_kernel g irreducible.ne_zero _).2 dvd_rfl),
    avoid _ (equation_simple g irreducible.separable),?_⟩
  rcases generic_transverse_partial (value g) (equation g) (equation_ne_zero g)
      (equation_kernel g irreducible.ne_zero) dominant with left | right
  · exact ⟨true, avoid _ (by simpa [transverseNumerator] using left)⟩
  · exact ⟨false, avoid _ (by simpa [transverseNumerator] using right)⟩

def closedValue (base : Chart → K) (t : K) : Ring5 K →ₐ[K] K :=
  aeval (Fin.cons t (base ∘ chartEntry))

theorem eval_chartSplit (base : Chart → K) (t : K) (p : Ring5 K) :
    ((chartSplit p).map (MvPolynomial.eval base)).eval t = closedValue base t p := by
  let evaluate : Ring5 K →ₐ[K] K :=
    (Polynomial.aeval t).comp ((Polynomial.mapAlgHom (MvPolynomial.aeval base)).comp
      (chartSplit (K:=K)).toAlgHom)
  have equality : evaluate = closedValue base t := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((chartSplit (X 0 : Ring5 K)).map (MvPolynomial.eval base)).eval t = _
      simp [closedValue, chartSplit_root]
    · change ((chartSplit (X j.succ : Ring5 K)).map (MvPolynomial.eval base)).eval t = _
      simp [closedValue, chartSplit_matrix]
  exact DFunLike.congr_fun equality p

private theorem eval_chart_path (base : Chart → K) (t : K) (a : Fin 4 → K)
    (z : PowerSeries K) (p : Ring5 K) :
    ((chartSplit p).map (chartFormalLine base (a ∘ chartEntry.symm))).eval z =
      aeval (path (closedValue base t) a z) p := by
  let evaluate : Ring5 K →ₐ[K] PowerSeries K :=
    ((Polynomial.aeval z).restrictScalars K).comp
      ((Polynomial.mapAlgHom (chartFormalLine base (a ∘ chartEntry.symm))).comp
        (chartSplit (K:=K)).toAlgHom)
  have equality : evaluate = aeval (path (closedValue base t) a z) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((chartSplit (X 0 : Ring5 K)).map
        (chartFormalLine base (a ∘ chartEntry.symm))).eval z = _
      simp [chartSplit_root, path]
    · change ((chartSplit (X j.succ : Ring5 K)).map
        (chartFormalLine base (a ∘ chartEntry.symm))).eval z = _
      simp [chartSplit_matrix, chartFormalLine, path, closedValue]
      exact mul_comm _ _
  exact DFunLike.congr_fun equality p

/-- The actual simple lift of the specified localized monic factor,
not a new, separately chosen root of the primitive numerator. -/
def closedMotion (base : Chart → K) {q : ChartCoeffs K}
    (opened : MvPolynomial.eval base q ≠ 0) (f : Polynomial (Localization.Away q)) (t : K) (a : Fin 4 → K) :
    PowerSeries K := formalRoot (f.map (formalAt base (a ∘ chartEntry.symm) opened)) t

theorem closed_motion_root (base : Chart → K) {q : ChartCoeffs K}
    (opened : MvPolynomial.eval base q ≠ 0) (f : Polynomial (Localization.Away q)) (t : K)
    (simple : IsCoprime f f.derivative) (root : (f.map (specializeAt base opened)).eval t = 0)
    (a : Fin 4 → K) :
    (f.map (formalAt base (a ∘ chartEntry.symm) opened)).eval (closedMotion base opened f t a) = 0 := by
  apply formalRoot_eval_zero
  · rw [formal_polynomial_specialization]
    exact root
  · rw [baseSlope, formal_polynomial_specialization]
    have sep : (f.map (specializeAt base opened)).Separable := by
      rw [Polynomial.Separable, Polynomial.derivative_map]
      exact simple.map (Polynomial.mapRingHom (specializeAt base opened))
    exact sep.eval₂_derivative_ne_zero (RingHom.id K) root

/-- The first coefficient in all directions is the same linear
implicit derivative of the actual localized root. This uses the
primitive relation and nonzero slope already needed by the finite
open argument, but not its transverse numerator guard. -/
theorem specialized_root_first (base : Chart → K) {q : ChartCoeffs K}
    (opened : MvPolynomial.eval base q ≠ 0) (f : Polynomial (Localization.Away q)) (t : K)
    (simple : IsCoprime f f.derivative) (root : (f.map (specializeAt base opened)).eval t = 0)
    (p : Ring5 K)
    (vanishes : f ∣ (chartSplit p).map (algebraMap (ChartCoeffs K) (Localization.Away q)))
    (denominator : IsCoprime f ((chartSplit (pderiv 0 p)).map (algebraMap (ChartCoeffs K) (Localization.Away q))))
    (a : Fin 4 → K) :
    PowerSeries.coeff 1 (closedMotion base opened f t a) =
      ∑ i : Fin 4, a i * implicitSlope (closedValue base t) p i.succ := by
  classical
  let mapBase := algebraMap (ChartCoeffs K) (Localization.Away q)
  let φ := specializeAt base opened
  have specialize : φ.comp mapBase = MvPolynomial.eval base :=
    RingHom.ext (specializeAt_on_polynomial base opened)
  have witness (w : Ring5 K) (guard : IsCoprime f ((chartSplit w).map mapBase)) :
      closedValue base t w ≠ 0 := by
    have survived := (specialized_root_tests φ f ((chartSplit p).map mapBase) ((chartSplit w).map mapBase)
      t vanishes guard root).2
    rw [Polynomial.map_map, specialize, eval_chartSplit] at survived
    exact survived
  have nonzero : closedValue base t (pderiv 0 p) ≠ 0 := witness _ denominator
  let z := closedMotion base opened f t
  have center (a : Fin 4 → K) : PowerSeries.constantCoeff (z a) = closedValue base t (X 0) := by
    change PowerSeries.constantCoeff (closedMotion base opened f t a) = (closedValue base t) (X 0)
    rw [closedMotion, formalRoot_constant]
    simp [closedValue]
  have actual (a : Fin 4 → K) : aeval (path (closedValue base t) a (z a)) p = 0 := by
    let A := a ∘ chartEntry.symm
    let ψ := formalAt base A opened
    have formalComp : ψ.comp mapBase = (chartFormalLine base A).toRingHom :=
      RingHom.ext (formalAt_on_polynomial base A opened)
    obtain ⟨quotient, equality⟩ := vanishes
    have same : ((chartSplit p).map (chartFormalLine base A)) = (f.map ψ) * (quotient.map ψ) := by
      change (chartSplit p).map (chartFormalLine base A).toRingHom = _
      rw [← formalComp, ← Polynomial.map_map, equality, Polynomial.map_mul]
    have lifted := closed_motion_root base opened f t simple root a
    change (f.map ψ).eval (z a) = 0 at lifted
    rw [← eval_chart_path, same, Polynomial.eval_mul, lifted, zero_mul]
  exact root_path_first (closedValue base t) p a (z a) (center a) (actual a) nonzero

/-- The four coefficients used by the determinant test describe
the first root coefficient in every chart direction. -/
theorem specialized_root_chart_first (base : Chart → K) {q : ChartCoeffs K}
    (opened : MvPolynomial.eval base q ≠ 0) (f : Polynomial (Localization.Away q)) (t : K)
    (simple : IsCoprime f f.derivative) (root : (f.map (specializeAt base opened)).eval t = 0)
    (p : Ring5 K)
    (vanishes : f ∣ (chartSplit p).map (algebraMap (ChartCoeffs K) (Localization.Away q)))
    (denominator : IsCoprime f ((chartSplit (pderiv 0 p)).map (algebraMap (ChartCoeffs K) (Localization.Away q))))
    (A : Chart → K) :
    PowerSeries.coeff 1 (closedMotion base opened f t (A ∘ chartEntry)) =
      MvPolynomial.eval A (matrixLinear (rootFirstCoefficients (closedMotion base opened f t))) := by
  classical
  have exactFirst := specialized_root_first base opened f t simple root p vanishes denominator
  have slopes (i : Fin 2 × Fin 2) :
      rootFirstCoefficients (closedMotion base opened f t) i =
        implicitSlope (closedValue base t) p (matrixIndex i).succ := by
    unfold rootFirstCoefficients
    rw [exactFirst, Finset.sum_eq_single (matrixIndex i)]
    · simp
    · intro j _ different
      simp [different]
    · simp
  rw [exactFirst, Fin.sum_univ_four]
  have e0 : chartEntry 0 = (0, 0) := by decide
  have e1 : chartEntry 1 = (1, 0) := by decide
  have e2 : chartEntry 2 = (0, 1) := by decide
  have e3 : chartEntry 3 = (1, 1) := by decide
  have m0 : (matrixIndex (0, 0)).succ = (1 : Fin 5) := by decide
  have m1 : (matrixIndex (1, 0)).succ = (2 : Fin 5) := by decide
  have m2 : (matrixIndex (0, 1)).succ = (3 : Fin 5) := by decide
  have m3 : (matrixIndex (1, 1)).succ = (4 : Fin 5) := by decide
  simp only [Function.comp_apply,e0,e1,e2,e3,matrixLinear,rowLinear,MvPolynomial.eval_add,
    MvPolynomial.eval_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,slopes,m0,m1,m2,m3,
    show (0 : Fin 4).succ = (1 : Fin 5) by decide,
    show (1 : Fin 4).succ = (2 : Fin 5) by decide,
    show (2 : Fin 4).succ = (3 : Fin 5) by decide,
    show (3 : Fin 4).succ = (4 : Fin 5) by decide]
  ring

/-- The finite-open guards suffice to recover a nonzero direction at
this actual specialized simple root. No dominance or generic-point
injectivity hypothesis is made on the specialized field. -/
theorem specialized_determinant_direction (base : Chart → K) {q : ChartCoeffs K}
    (opened : MvPolynomial.eval base q ≠ 0) (f : Polynomial (Localization.Away q)) (t : K)
    (simple : IsCoprime f f.derivative) (root : (f.map (specializeAt base opened)).eval t = 0)
    (p : Ring5 K) (row : Bool)
    (vanishes : f ∣ (chartSplit p).map (algebraMap (ChartCoeffs K) (Localization.Away q)))
    (denominator : IsCoprime f ((chartSplit (pderiv 0 p)).map (algebraMap (ChartCoeffs K) (Localization.Away q))))
    (numerator : IsCoprime f ((chartSplit (transverseNumerator p row)).map
      (algebraMap (ChartCoeffs K) (Localization.Away q)))) :
    transverseDirection ![1,t] (rootFirstCoefficients (closedMotion base opened f t)) ≠ 0 := by
  classical
  let mapBase := algebraMap (ChartCoeffs K) (Localization.Away q)
  let φ := specializeAt base opened
  have specialize : φ.comp mapBase = MvPolynomial.eval base :=
    RingHom.ext (specializeAt_on_polynomial base opened)
  have witness (w : Ring5 K) (guard : IsCoprime f ((chartSplit w).map mapBase)) :
      closedValue base t w ≠ 0 := by
    have survived := (specialized_root_tests φ f ((chartSplit p).map mapBase) ((chartSplit w).map mapBase)
      t vanishes guard root).2
    rw [Polynomial.map_map, specialize, eval_chartSplit] at survived
    exact survived
  have nonzero : closedValue base t (pderiv 0 p) ≠ 0 := witness _ denominator
  have tested : closedValue base t (transverseNumerator p row) ≠ 0 := witness _ numerator
  let z := closedMotion base opened f t
  have slopes (i : Fin 2 × Fin 2) :
      rootFirstCoefficients z i = implicitSlope (closedValue base t) p (matrixIndex i).succ := by
    unfold rootFirstCoefficients
    rw [specialized_root_first base opened f t simple root p vanishes denominator]
    rw [Finset.sum_eq_single (matrixIndex i)]
    · simp
    · intro j _ different
      simp [different]
    · simp
  have closedRoot : closedValue base t (X 0) = t := by simp [closedValue]
  change transverseDirection ![1,t] (rootFirstCoefficients z) ≠ 0
  intro vanishesDirection
  cases row
  · have coordinate := congrFun vanishesDirection (0 : Fin 2)
    apply tested
    simp only [transverseNumerator, Bool.false_eq_true, ↓reduceIte, map_sub, map_mul, closedRoot]
    have equality :
        implicitSlope (closedValue base t) p 4 - t * implicitSlope (closedValue base t) p 2 = 0 := by
      simpa [transverseDirection, slopes, matrixIndex] using coordinate
    simp only [implicitSlope] at equality
    field_simp [nonzero] at equality
    linear_combination -equality
  · have coordinate := congrFun vanishesDirection (1 : Fin 2)
    apply tested
    simp only [transverseNumerator, ↓reduceIte, map_sub, map_mul, closedRoot]
    have equality :
        t * implicitSlope (closedValue base t) p 1 - implicitSlope (closedValue base t) p 3 = 0 := by
      simpa [transverseDirection, slopes, matrixIndex] using coordinate
    simp only [implicitSlope] at equality
    field_simp [nonzero] at equality
    linear_combination equality

end

end KiwiLean.R402.SpecializedRootSlope

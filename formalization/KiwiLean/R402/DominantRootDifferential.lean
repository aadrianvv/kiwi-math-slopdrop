module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A dominant root hypersurface has a transverse derivative

Use five coordinates `(t,A₁₁,A₂₁,A₁₂,A₂₂)` in the affine
frame `u=(1,t)`. In the coordinates
`(t,x=A₁₁+t A₁₂,y=A₂₁+t A₂₂,a=A₁₂,b=A₂₂)`,
the point map is projection to its first three coordinates.
A hypersurface with dominant point map must have an equation
involving one of the last two coordinates. In characteristic zero
one corresponding partial is nonzero and of smaller total degree,
so it does not vanish at the generic point of the hypersurface.

The inputs are an actual principal kernel and algebraic independence
of the point coordinates, written as injectivity of a polynomial map.
This is the differential calculation after dominance, not the
incidence classification or a good-fibre existence theorem.
-/

namespace KiwiLean.R402.DominantRootDifferential

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

abbrev Ring5 (K : Type*) [Field K] := MvPolynomial (Fin 5) K

/-- Express the old chart coordinates in the point-adapted coordinates. -/
def toPoint : Ring5 K →ₐ[K] Ring5 K :=
  aeval ![X 0, X 1 - X 3 * X 0, X 2 - X 4 * X 0, X 3, X 4]

/-- Express the point-adapted coordinates in the old chart coordinates. -/
def toChart : Ring5 K →ₐ[K] Ring5 K :=
  aeval ![X 0, X 1 + X 3 * X 0, X 2 + X 4 * X 0, X 3, X 4]

theorem toPoint_toChart (p : Ring5 K) : toPoint (toChart p) = p := by
  have identity : (toPoint (K:=K)).comp toChart = AlgHom.id K (Ring5 K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [toPoint, toChart]
  exact DFunLike.congr_fun identity p

theorem toChart_toPoint (p : Ring5 K) : toChart (toPoint p) = p := by
  have identity : (toChart (K:=K)).comp toPoint = AlgHom.id K (Ring5 K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [toPoint, toChart]
  exact DFunLike.congr_fun identity p

private theorem shear_chain (i j : Fin 5)
    (onGenerators : ∀ h : Fin 5,
      pderiv i (toPoint (X h : Ring5 K)) =
        toPoint (pderiv i (X h) - X 0 * pderiv j (X h)))
    (p : Ring5 K) :
    pderiv i (toPoint p) = toPoint (pderiv i p - X 0 * pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
      simp only [map_add, map_sub, map_mul, hp, hq]
      ring
  | mul_X p h hp =>
      simp only [map_mul, pderiv_mul, hp, onGenerators, map_sub, map_add]
      ring

theorem point_transverse_a (p : Ring5 K) :
    pderiv 3 (toPoint p) = toPoint (pderiv 3 p - X 0 * pderiv 1 p) := by
  apply shear_chain
  intro i
  fin_cases i <;> simp [toPoint]

theorem point_transverse_b (p : Ring5 K) :
    pderiv 4 (toPoint p) = toPoint (pderiv 4 p - X 0 * pderiv 2 p) := by
  apply shear_chain
  intro i
  fin_cases i <;> simp [toPoint]

private theorem pderiv_totalDegree_lt {σ : Type*} (i : σ) (p : MvPolynomial σ K)
    (nonzero : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨s, member, degree⟩ := (pderiv i p).support.exists_mem_eq_sup
    (support_nonempty.mpr nonzero) (fun e => e.sum fun _ n => n)
  have child := mem_support_iff.mp member
  rw [coeff_pderiv] at child
  have parent : s + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul child)
  have bound := le_totalDegree parent
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at bound
  simp only [Finsupp.sum_single_index] at bound
  rw [MvPolynomial.totalDegree, degree]
  omega

private theorem pderiv_ne_zero_of_mem_vars [CharZero K] {σ : Type*}
    (p : MvPolynomial σ K) (i : σ) (occurs : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  classical
  obtain ⟨s, member, positive⟩ := (mem_vars_iff_mem_support i).mp occurs
  have present := Finsupp.mem_support_iff.mp positive
  have cancel : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    Finsupp.sub_add_single_one_cancel present
  intro zero
  have coefficient := congrArg (fun q : MvPolynomial σ K => q.coeff (s - Finsupp.single i 1)) zero
  rw [coeff_pderiv, cancel, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at coefficient
  let n := (s - Finsupp.single i (1 : ℕ)) i
  have factor : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (mul_ne_zero (mem_support_iff.mp member) factor) coefficient

/-- The variables `t,x,y` in the point-adapted chart. -/
def pointIndex (i : Fin 3) : Fin 5 := Fin.castLE (by decide) i

variable {L : Type*} [Field L] [Algebra K L] [CharZero K]

/-- Algebraic independence of the three point coordinates is exactly
injectivity on their polynomial ring. The generic kernel of the old
coordinates is the principal ideal of the actual root equation. -/
theorem generic_transverse_partial (evalRoot : Ring5 K →ₐ[K] L)
    (p : Ring5 K) (nonzero : p ≠ 0)
    (kernel : ∀ g, evalRoot g = 0 ↔ p ∣ g)
    (dominant : Function.Injective (((evalRoot.comp toChart).comp (rename pointIndex)) :
      MvPolynomial (Fin 3) K →ₐ[K] L)) :
    evalRoot (pderiv 3 p - X 0 * pderiv 1 p) ≠ 0 ∨
      evalRoot (pderiv 4 p - X 0 * pderiv 2 p) ≠ 0 := by
  classical
  let P := toPoint p
  have Pnonzero : P ≠ 0 := by
    intro zero
    apply nonzero
    simpa [P, toChart_toPoint] using congrArg (toChart (K:=K)) zero
  have present : 3 ∈ P.vars ∨ 4 ∈ P.vars := by
    by_contra absent
    push Not at absent
    have small : (↑P.vars : Set (Fin 5)) ⊆ Set.range pointIndex := by
      intro i hi
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact (absent.1 hi).elim
      · exact (absent.2 hi).elim
    have injection : Function.Injective pointIndex := Fin.castLE_injective (by decide : 3 ≤ 5)
    obtain ⟨Q, equation⟩ := exists_rename_eq_of_vars_subset_range P pointIndex injection small
    have key : ((evalRoot.comp toChart).comp (rename pointIndex)) Q =
        ((evalRoot.comp toChart).comp (rename pointIndex)) 0 := by
      change evalRoot (toChart (rename pointIndex Q)) = _
      rw [equation]
      simp only [P, toChart_toPoint, map_zero]
      exact (kernel p).2 dvd_rfl
    exact Pnonzero (by rw [← equation, dominant key, map_zero])
  have nonvanish (i : Fin 5) (occurs : i ∈ P.vars) :
      evalRoot (toChart (pderiv i P)) ≠ 0 := by
    intro zero
    have diff : pderiv i P ≠ 0 := pderiv_ne_zero_of_mem_vars P i occurs
    obtain ⟨r, quotient⟩ := (kernel _).mp zero
    have divides : P ∣ pderiv i P := by
      refine ⟨toPoint r, ?_⟩
      simpa only [map_mul, toPoint_toChart] using congrArg (toPoint (K:=K)) quotient
    exact (not_lt_of_ge (totalDegree_le_of_dvd_of_isDomain divides diff))
      (pderiv_totalDegree_lt i P diff)
  rcases present with a | b
  · left
    simpa only [P, point_transverse_a, toChart_toPoint] using nonvanish 3 a
  · right
    simpa only [P, point_transverse_b, toChart_toPoint] using nonvanish 4 b

/-- The coefficients supplied by implicit differentiation at a simple root. -/
def implicitSlope (evalRoot : Ring5 K →ₐ[K] L) (p : Ring5 K) (i : Fin 5) : L :=
  -(evalRoot (pderiv i p) / evalRoot (pderiv 0 p))

/-- The vector used by the determinant jet is nonzero at the generic
point of a dominant simple root hypersurface; its coordinates are
`(ℓ₂₂-t ℓ₂₁, t ℓ₁₁-ℓ₁₂)`. -/
theorem generic_determinant_direction_ne_zero (evalRoot : Ring5 K →ₐ[K] L)
    (p : Ring5 K) (nonzero : p ≠ 0)
    (kernel : ∀ g, evalRoot g = 0 ↔ p ∣ g)
    (dominant : Function.Injective (((evalRoot.comp toChart).comp (rename pointIndex)) :
      MvPolynomial (Fin 3) K →ₐ[K] L))
    (simple : evalRoot (pderiv 0 p) ≠ 0) :
    (implicitSlope evalRoot p 4 - evalRoot (X 0) * implicitSlope evalRoot p 2,
      evalRoot (X 0) * implicitSlope evalRoot p 1 - implicitSlope evalRoot p 3) ≠ (0,0) := by
  have a : evalRoot (X 0) * implicitSlope evalRoot p 1 - implicitSlope evalRoot p 3 =
      evalRoot (pderiv 3 p - X 0 * pderiv 1 p) / evalRoot (pderiv 0 p) := by
    simp only [implicitSlope, map_sub, map_mul]
    field_simp
    ring
  have b : implicitSlope evalRoot p 4 - evalRoot (X 0) * implicitSlope evalRoot p 2 =
      -(evalRoot (pderiv 4 p - X 0 * pderiv 2 p) / evalRoot (pderiv 0 p)) := by
    simp only [implicitSlope, map_sub, map_mul]
    field_simp
    ring
  intro zero
  rw [a,b] at zero
  rcases generic_transverse_partial evalRoot p nonzero kernel dominant with h | h
  · exact (div_ne_zero h simple) (congrArg Prod.snd zero)
  · exact (neg_ne_zero.mpr (div_ne_zero h simple)) (congrArg Prod.fst zero)

end

end KiwiLean.R402.DominantRootDifferential

import KiwiLean.R400.GammaTwoGeneration
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# A based-generator issue in BE §§5–6

Knowing that two monodromies are individually conjugate to A² and B
does not in general identify the subgroup they generate. At the
actual trace-six extremal word it does: normalize the first element
to A² and read the lower-right entry of the second conjugator from
the trace. Its second column is, up to sign, a horizontal translate
of (0, 1), so the same further conjugation normalizes both elements.
This file does not construct the lifts of the two puncture loops.
-/

namespace KiwiLean.R400.TraceSixBasedGenerators

open Matrix Matrix.SpecialLinearGroup LambdaWordMonodromy
open scoped MatrixGroups

abbrev A : SL(2, ℤ) := generatorSL Letter.A
abbrev B : SL(2, ℤ) := generatorSL Letter.B

def signedTrace (g : SL(2, ℤ)) : ℤ := (g : IntMatrix).trace

def conjugate (g x : SL(2, ℤ)) : SL(2, ℤ) := g * x * g⁻¹

private theorem conjugate_mul (g x y : SL(2, ℤ)) :
    conjugate g (x*y) = conjugate g x * conjugate g y := by
  unfold conjugate
  group

private theorem conjugate_comp (u v x : SL(2, ℤ)) :
    conjugate u (conjugate v x) = conjugate (u*v) x := by
  unfold conjugate
  group

theorem signedTrace_conjugate (g x : SL(2, ℤ)) :
    signedTrace (conjugate g x) = signedTrace x := by
  rw [signedTrace, signedTrace, conjugate, coe_mul, coe_mul, Matrix.trace_mul_comm,
    ← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul]

private theorem square_A_matrix : ((A^2 : SL(2, ℤ)) : IntMatrix) = !![1, 4; 0, 1] := by
  rw [pow_two, coe_mul, show (A : IntMatrix) = !![1, 2; 0, 1] from rfl, Matrix.mul_fin_two]
  norm_num

private theorem B_matrix : (B : IntMatrix) = !![1, 0; -2, 1] := rfl

/-- The second column of C completely controls its conjugate of B. -/
theorem conjugate_B_matrix (C : SL(2, ℤ)) :
    (conjugate C B : IntMatrix) =
      !![1 - 2 * C 0 1 * C 1 1, 2 * (C 0 1)^2;
        -2 * (C 1 1)^2, 1 + 2 * C 0 1 * C 1 1] := by
  have determinant := det_coe C
  rw [Matrix.det_fin_two] at determinant
  rw [conjugate, coe_mul, coe_mul, coe_inv, Matrix.adjugate_fin_two, B_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith only [determinant]

/-- The signed trace of the normalized product is exactly 2−8d². -/
theorem signedTrace_doubleA_conjugateB (C : SL(2, ℤ)) :
    signedTrace (A^2 * conjugate C B) = 2 - 8 * (C 1 1)^2 := by
  rw [signedTrace, coe_mul, square_A_matrix, conjugate_B_matrix, Matrix.mul_fin_two,
    Matrix.trace_fin_two_of]
  ring

private theorem secondColumn_bottom_sign {d : ℤ} (magnitude : (2-8*d^2).natAbs = 6) :
    d = 1 ∨ d = -1 := by
  have signed : 2 - 8 * d ^ 2 = (6 : ℤ) ∨ 2 - 8 * d ^ 2 = -6 := by
    exact Int.natAbs_eq_natAbs_iff.mp (show (2-8*d^2).natAbs = (6:ℤ).natAbs from magnitude)
  have sq : d ^ 2 = 1 := by
    rcases signed with impossible | correct
    · exfalso
      linarith only [impossible, sq_nonneg d]
    · linarith only [correct]
  have factored : (d-1)*(d+1) = 0 := by linear_combination sq
  rcases mul_eq_zero.mp factored with plus | minus
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Horizontal shifts by even integers are the actual A translations. -/
def horizontal (k : ℤ) : SL(2, ℤ) := ModularGroup.T ^ (2*k)

private theorem horizontal_matrix (k : ℤ) :
    (horizontal k : IntMatrix) = !![1, 2*k; 0, 1] :=
  ModularGroup.coe_T_zpow (2*k)

theorem horizontal_levelTwo (k : ℤ) :
    horizontal k ∈ CongruenceSubgroup.Gamma 2 :=
  CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 (2*k) ⟨k,rfl⟩

theorem horizontal_commutes_doubleA (k : ℤ) : conjugate (horizontal k) (A^2) = A^2 := by
  have ha : A = ModularGroup.T ^ (2 : ℤ) :=
    Subtype.ext ((ModularGroup.coe_T_zpow 2).symm)
  rw [ha]
  unfold horizontal conjugate
  group

/-- An even top-right entry and trace magnitude six make the residual
conjugate of B a true horizontal translate, with no free-choice stem. -/
theorem conjugateB_eq_horizontal {C : SL(2, ℤ)}
    (levelTwo : C ∈ CongruenceSubgroup.Gamma 2)
    (traceSix : (signedTrace (A^2 * conjugate C B)).natAbs = 6) :
    ∃ k : ℤ, conjugate C B = conjugate (horizontal k) B := by
  rw [signedTrace_doubleA_conjugateB] at traceSix
  have hd := secondColumn_bottom_sign traceSix
  have evenTop : (2:ℤ) ∣ C 0 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (C 0 1) 2).mp
      (CongruenceSubgroup.Gamma_mem.mp levelTwo).2.1
  rcases evenTop with ⟨r, hr⟩
  rcases hd with plus | minus
  · refine ⟨r, Subtype.ext ?_⟩
    simp only [conjugate_B_matrix, horizontal_matrix, hr, plus, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine ⟨-r, Subtype.ext ?_⟩
    rw [conjugate_B_matrix, conjugate_B_matrix, horizontal_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> rw [hr, minus] <;> ring_nf

/-- Positive based lifts in the extremal trace-six case can be
conjugated *simultaneously* to A² and B inside level two. -/
theorem traceSix_simultaneous_conjugation {x y u v : SL(2, ℤ)}
    (uLevel : u ∈ CongruenceSubgroup.Gamma 2) (vLevel : v ∈ CongruenceSubgroup.Gamma 2)
    (xBased : x = conjugate u (A^2)) (yBased : y = conjugate v B)
    (traceSix : (signedTrace (x*y)).natAbs = 6) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2, x = conjugate g (A^2) ∧ y = conjugate g B := by
  let C := u⁻¹ * v
  have Clevel : C ∈ CongruenceSubgroup.Gamma 2 :=
    (CongruenceSubgroup.Gamma 2).mul_mem ((CongruenceSubgroup.Gamma 2).inv_mem uLevel) vLevel
  have commonBase : y = conjugate u (conjugate C B) := by
    rw [yBased, conjugate_comp]
    dsimp only [C]
    rw [mul_inv_cancel_left]
  have traceNormalized : (signedTrace (A^2 * conjugate C B)).natAbs = 6 := by
    simpa only [xBased, commonBase, ← conjugate_mul, signedTrace_conjugate] using traceSix
  obtain ⟨k, hk⟩ := conjugateB_eq_horizontal Clevel traceNormalized
  refine ⟨u * horizontal k, (CongruenceSubgroup.Gamma 2).mul_mem uLevel (horizontal_levelTwo k), ?_, ?_⟩
  · rw [← conjugate_comp, horizontal_commutes_doubleA, xBased]
  · rw [commonBase, hk, conjugate_comp]


/-- At the level of based positive SL lifts the two generated subgroups
are literally related by the inner automorphism found above. -/
theorem traceSix_based_subgroup_conjugate {x y u v : SL(2, ℤ)}
    (uLevel : u ∈ CongruenceSubgroup.Gamma 2) (vLevel : v ∈ CongruenceSubgroup.Gamma 2)
    (xBased : x = conjugate u (A^2)) (yBased : y = conjugate v B)
    (traceSix : (signedTrace (x*y)).natAbs = 6) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2,
      Subgroup.closure ({x, y} : Set (SL(2, ℤ))) =
        (Subgroup.closure ({A^2, B} : Set (SL(2, ℤ)))).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, level, ax, byy⟩ := traceSix_simultaneous_conjugation uLevel vLevel xBased yBased traceSix
  refine ⟨g, level, ?_⟩
  rw [MonoidHom.map_closure, Set.image_pair]
  change Subgroup.closure ({x, y} : Set (SL(2, ℤ))) =
    Subgroup.closure ({conjugate g (A^2), conjugate g B} : Set (SL(2, ℤ)))
  rw [← ax, ← byy]

private theorem signedTrace_neg (g : SL(2, ℤ)) : signedTrace (-g) = -(signedTrace g) := by
  simp only [signedTrace, coe_neg, Matrix.trace_neg]

/-- The same conclusion in the actual upper-half-plane deck action,
allowing either common-sign representative for each of the two PSL
generators. This does not identify the two signs as matrices. -/
theorem traceSix_simultaneous_deck_action {x y u v : SL(2, ℤ)}
    (uLevel : u ∈ CongruenceSubgroup.Gamma 2) (vLevel : v ∈ CongruenceSubgroup.Gamma 2)
    (xSigns : x = conjugate u (A^2) ∨ x = -(conjugate u (A^2)))
    (ySigns : y = conjugate v B ∨ y = -(conjugate v B))
    (traceSix : (signedTrace (x*y)).natAbs = 6) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2,
      (∀ t : UpperHalfPlane, x • t = conjugate g (A^2) • t) ∧
      (∀ t : UpperHalfPlane, y • t = conjugate g B • t) := by
  have tracePositive : (signedTrace (conjugate u (A^2) * conjugate v B)).natAbs = 6 := by
    rcases xSigns with xeq | xeq <;> rcases ySigns with yeq | yeq <;>
      simpa only [xeq, yeq, neg_mul, mul_neg, signedTrace_neg, Int.natAbs_neg] using traceSix
  obtain ⟨g, level, ax, byy⟩ :=
    traceSix_simultaneous_conjugation uLevel vLevel rfl rfl tracePositive
  refine ⟨g, level, ?_, ?_⟩
  · intro t
    rcases xSigns with same | opp
    · rw [same, ax]
    · rw [opp, ModularGroup.SL_neg_smul, ax]
  · intro t
    rcases ySigns with same | opp
    · rw [same, byy]
    · rw [opp, ModularGroup.SL_neg_smul, byy]

end KiwiLean.R400.TraceSixBasedGenerators

import KiwiLean.R400.TraceSixLiftEndpoint
import KiwiLean.R400.TraceSixBasedGenerators
import KiwiLean.R400.LambdaFibres

/-!
# Put both genuine puncture generators on one λ sheet

Separate free homotopies do not supply identical basings. Start on
the sheet that gives A² and change the other one by C ∈ Γ(2). The
actual product then has the endpoint A²(CBC⁻¹). Its marked word can
be chosen with the same absolute trace. The annular trace cutoff 18
forces |C₂₂| = 1, so a single horizontal translation corrects the
second generator while leaving the first one unchanged.
-/

namespace KiwiLean.R400.TraceSixCommonSheet

open Set Function unitInterval UpperHalfPlane
open scoped MatrixGroups
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open LambdaLevelTwo LambdaFibres TraceSixBasedGenerators TraceSixLiftEndpoint

noncomputable section

/-- Monodromy commutes with the genuine level-two action. -/
theorem endpoint_translate {x y : PuncturedPlane} (p : Path x y)
    (τ υ : Fibre x) {g : SL(2, ℤ)} (level : g ∈ CongruenceSubgroup.Gamma 2)
    (same : (υ : ℍ) = g • (τ : ℍ)) :
    (endpoint p υ : ℍ) = g • (endpoint p τ : ℍ) := by
  obtain ⟨w, hw⟩ := gammaTwo_has_marked_word_action g level
  rw [← hw] at same ⊢
  exact endpoint_word_translate p τ υ w same

/-- Apply the small-radius trace criterion to a specified matrix endpoint,
not a representative selected independently of the sheets. -/
theorem trace_bound_of_endpoint {x : PuncturedPlane} (p : Path x x)
    {y : ℝ} {hy : 1 ≤ y}
    (short : ∀ w : Word, Nonempty (ClosedLoopHomotopy (wordLoop y hy w) p) →
      (wordMatrix w).trace.natAbs < 18)
    (τ : Fibre x) {g : SL(2, ℤ)} (level : g ∈ CongruenceSubgroup.Gamma 2)
    (reaches : (endpoint p τ : ℍ) = g • (τ : ℍ)) :
    (signedTrace g).natAbs < 18 := by
  obtain ⟨w, hw⟩ := gammaTwo_has_marked_word_up_to_sign g level
  have act : wordSL w • (τ : ℍ) = g • (τ : ℍ) := by
    rcases hw with eq | eq
    · rw [eq]
    · rw [eq, ModularGroup.SL_neg_smul]
  have mag := short w (free_marking_of_endpoint p y hy w τ (reaches.trans act.symm))
  rw [← wordSL_coe] at mag
  rcases hw with eq | eq
  · rw [eq] at mag
    exact mag
  · rw [eq, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, Int.natAbs_neg] at mag
    exact mag

/-- Here the zero lower-right entry is excluded by level two, not an
assumption that this word is already hyperbolic. -/
theorem trace_six_of_short {C : SL(2, ℤ)} (level : C ∈ CongruenceSubgroup.Gamma 2)
    (short : (signedTrace (A^2 * conjugate C B)).natAbs < 18) :
    (signedTrace (A^2 * conjugate C B)).natAbs = 6 := by
  rw [signedTrace_doubleA_conjugateB] at short ⊢
  have nz : C 1 1 ≠ 0 := by
    intro eq
    have d := (CongruenceSubgroup.Gamma_mem.mp level).2.2.2
    rw [eq] at d
    norm_num at d
  have lo : -1 ≤ C 1 1 := by
    by_contra! h
    have sq : 4 ≤ (C 1 1)^2 := by nlinarith [show C 1 1 ≤ -2 by omega]
    omega
  have hi : C 1 1 ≤ 1 := by
    by_contra! h
    have sq : 4 ≤ (C 1 1)^2 := by nlinarith [show 2 ≤ C 1 1 by omega]
    omega
  rcases (show C 1 1 = 1 ∨ C 1 1 = -1 by omega) with eq | eq <;> rw [eq] <;> norm_num

private theorem correct_sheet {x : PuncturedPlane} (p : Path x x) (τ υ : Fibre x)
    {g : SL(2, ℤ)} (level : g ∈ CongruenceSubgroup.Gamma 2) (M : SL(2, ℤ))
    (change : (υ : ℍ) = g⁻¹ • (τ : ℍ))
    (reaches : (endpoint p τ : ℍ) = conjugate g M • (τ : ℍ)) :
    (endpoint p υ : ℍ) = M • (υ : ℍ) := by
  rw [endpoint_translate p τ υ ((CongruenceSubgroup.Gamma 2).inv_mem level) change,
    reaches, conjugate, mul_smul, mul_smul, inv_smul_smul, change]

/-- At the same actual preimage of the common base point, the two
lifted loops finish respectively at A²τ and Bτ. No simultaneous
choice of connectors or marked word for the product is supplied. -/
theorem common_sheet_of_short_lobes {x : PuncturedPlane} (l r : Path x x)
    {y : ℝ} {hy : 1 ≤ y}
    (left : ClosedLoopHomotopy (wordLoop y hy [.A, .A]) l)
    (right : ClosedLoopHomotopy (wordLoop y hy [.B]) r)
    (short : ∀ w : Word, Nonempty (ClosedLoopHomotopy (wordLoop y hy w) (l.trans r)) →
      (wordMatrix w).trace.natAbs < 18) :
    ∃ τ : Fibre x, (endpoint l τ : ℍ) = (A^2 : SL(2, ℤ)) • (τ : ℍ) ∧
      (endpoint r τ : ℍ) = B • (τ : ℍ) := by
  obtain ⟨τ, hL⟩ := exists_sheet_of_free_marking left
  obtain ⟨s, hR⟩ := exists_sheet_of_free_marking right
  have double : wordSL [.A, .A] = A^2 := by rw [wordSL_cons, wordSL_cons, wordSL_nil, mul_one, pow_two]
  have single : wordSL [.B] = B := by rw [wordSL_cons, wordSL_nil, mul_one]
  rw [double] at hL
  rw [single] at hR
  obtain ⟨C, hC, changes⟩ := (lambdaMap_eq_iff_gammaTwo_action s τ).mp (s.2.trans τ.2.symm)
  have companion : (endpoint r τ : ℍ) = conjugate C B • (τ : ℍ) := by
    rw [endpoint_translate r s τ hC changes.symm, hR, conjugate, mul_smul, mul_smul,
      ← changes, inv_smul_smul]
  let Γ := CongruenceSubgroup.Gamma 2
  have hA : A^2 ∈ Γ := Γ.pow_mem (generatorSL_mem_GammaTwo .A) _
  have level : A^2 * conjugate C B ∈ Γ :=
    Γ.mul_mem hA (Γ.mul_mem (Γ.mul_mem hC (generatorSL_mem_GammaTwo .B)) (Γ.inv_mem hC))
  have product : (endpoint (l.trans r) τ : ℍ) = (A^2 * conjugate C B) • (τ : ℍ) := by
    rw [endpoint_trans, endpoint_translate r τ (endpoint l τ) hA hL, companion, mul_smul]
  have six := trace_six_of_short hC (trace_bound_of_endpoint (l.trans r) short τ level product)
  obtain ⟨k, hk⟩ := conjugateB_eq_horizontal hC six
  let g := horizontal k
  have hg := horizontal_levelTwo k
  let υ : Fibre x := ⟨g⁻¹ • (τ : ℍ),
    (lambdaMap_gammaTwo_invariant g⁻¹ (Γ.inv_mem hg) τ).trans τ.2⟩
  refine ⟨υ, correct_sheet l τ υ hg (A^2) rfl ?_, correct_sheet r τ υ hg B rfl ?_⟩
  · rwa [horizontal_commutes_doubleA]
  · rwa [← hk]

end
end KiwiLean.R400.TraceSixCommonSheet

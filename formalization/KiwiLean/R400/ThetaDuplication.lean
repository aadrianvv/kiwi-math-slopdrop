module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Jacobi duplication by the two parity cosets

The integer change of variables (m,n) ↦ ((m+n)/2,(m-n)/2) splits
the Gaussian square into two pieces: integer pairs and pairs of
half-integers. This is the actual reindexing of absolutely convergent
double series. The offset 0 gives the theta3 duplication; offset 1/2
gives theta2 duplication, with a whole-integer shift on one factor.
-/

namespace KiwiLean.R400.ThetaDuplication

noncomputable section

/-- Both inverse branches are integral, even when the transformed
variables before subtracting the half offsets would be half-integers. -/
def paritySplit : (ℤ × ℤ) ≃ ((ℤ × ℤ) ⊕ (ℤ × ℤ)) where
  toFun p :=
    if (p.1 + p.2) % 2 = 0 then .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else .inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  invFun
    | .inl (a, b) => (a + b, a - b)
    | .inr (a, b) => (a + b + 1, a - b)
  left_inv := by
    rintro ⟨m, n⟩
    dsimp
    by_cases even : (m + n) % 2 = 0
    · simp only [even, ite_true]
      exact Prod.ext (by omega) (by omega)
    · simp only [even, ite_false]
      exact Prod.ext (by omega) (by omega)
  right_inv := by
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · dsimp
      have even : ((a + b) + (a - b)) % 2 = 0 := by omega
      rw [ite_eq_left even]
      congr 1
      apply Prod.ext <;> dsimp <;> omega
    · dsimp
      have odd : ((a + b + 1) + (a - b)) % 2 ≠ 0 := by omega
      rw [ite_eq_right odd]
      congr 1
      apply Prod.ext <;> dsimp <;> omega

def gaussianTerm (L offset : ℂ) (j : ℤ) : ℂ :=
  Complex.exp (((j : ℂ) + offset) ^ 2 * L)

def gaussian (L offset : ℂ) : ℂ := ∑' j : ℤ, gaussianTerm L offset j

private theorem logToUpper {L : ℂ} (negative : L.re < 0) :
    0 < (L / ((Real.pi : ℂ) * Complex.I)).im := by
  have collapse : L / ((Real.pi : ℂ) * Complex.I) = (-Complex.I * L) / (Real.pi : ℂ) := by
    have piNe : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [piNe, Complex.I_ne_zero]
    ring_nf
    simp
  rw [collapse, Complex.div_ofReal_im]
  simp [Complex.mul_im, Complex.neg_im, negative, Real.pi_pos]

theorem summable_norm_gaussianTerm {L : ℂ} (negative : L.re < 0) (offset : ℂ) :
    Summable (fun j : ℤ => ‖gaussianTerm L offset j‖) := by
  let τ := L / ((Real.pi : ℂ) * Complex.I)
  let z := offset * τ
  have h : Summable (fun j : ℤ => jacobiTheta₂_term j z τ) :=
    (summable_jacobiTheta₂_term_iff z τ).mpr (logToUpper negative)
  have term (j : ℤ) :
      gaussianTerm L offset j = Complex.exp (offset ^ 2 * L) * jacobiTheta₂_term j z τ := by
    rw [gaussianTerm, jacobiTheta₂_term, ← Complex.exp_add]
    unfold z τ
    have piNe : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    congr 1
    field_simp [piNe, Complex.I_ne_zero]
    ring
  simpa only [term, norm_mul] using h.norm.mul_left ‖Complex.exp (offset ^ 2 * L)‖

private theorem gaussianProduct_hasSum {L : ℂ} (negative : L.re < 0) (a b : ℂ) :
    HasSum (fun p : ℤ × ℤ => gaussianTerm L a p.1 * gaussianTerm L b p.2)
      (gaussian L a * gaussian L b) := by
  have hs := summable_norm_gaussianTerm negative a
  have ht := summable_norm_gaussianTerm negative b
  exact hs.of_norm.hasSum.mul ht.of_norm.hasSum (summable_mul_of_summable_norm hs ht)

/-- Master duplication formula, including both exact offsets in R400. -/
theorem gaussian_square {L : ℂ} (negative : L.re < 0) (a : ℂ) :
    gaussian L a ^ 2 =
      gaussian (2 * L) a * gaussian (2 * L) 0 +
        gaussian (2 * L) (a + 1 / 2) * gaussian (2 * L) (1 / 2) := by
  let f : ℤ × ℤ → ℂ := fun p => gaussianTerm L a p.1 * gaussianTerm L a p.2
  let g : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) → ℂ := f ∘ paritySplit.symm
  have doubled : (2 * L).re < 0 := by
    simpa [Complex.mul_re] using (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) negative)
  have leftEq (p : ℤ × ℤ) : g (.inl p) =
      gaussianTerm (2 * L) a p.1 * gaussianTerm (2 * L) 0 p.2 := by
    rcases p with ⟨m, n⟩
    change gaussianTerm L a (m + n) * gaussianTerm L a (m - n) = _
    rw [gaussianTerm, gaussianTerm, gaussianTerm, gaussianTerm, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have rightEq (p : ℤ × ℤ) : g (.inr p) =
      gaussianTerm (2 * L) (a + 1 / 2) p.1 * gaussianTerm (2 * L) (1 / 2) p.2 := by
    rcases p with ⟨m, n⟩
    change gaussianTerm L a (m + n + 1) * gaussianTerm L a (m - n) = _
    rw [gaussianTerm, gaussianTerm, gaussianTerm, gaussianTerm, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have left : HasSum (g ∘ Sum.inl) (gaussian (2 * L) a * gaussian (2 * L) 0) := by
    rw [show g ∘ Sum.inl = (fun p : ℤ × ℤ => gaussianTerm (2 * L) a p.1 *
      gaussianTerm (2 * L) 0 p.2) from funext leftEq]
    exact gaussianProduct_hasSum doubled a 0
  have right : HasSum (g ∘ Sum.inr) (gaussian (2 * L) (a + 1 / 2) * gaussian (2 * L) (1 / 2)) := by
    rw [show g ∘ Sum.inr = (fun p : ℤ × ℤ => gaussianTerm (2 * L) (a + 1 / 2) p.1 *
      gaussianTerm (2 * L) (1 / 2) p.2) from funext rightEq]
    exact gaussianProduct_hasSum doubled (a + 1 / 2) (1 / 2)
  have h : HasSum g (gaussian L a * gaussian L a) :=
    paritySplit.symm.hasSum_iff.mpr (gaussianProduct_hasSum negative a a)
  rw [pow_two]
  exact h.unique (left.sum right)

theorem gaussian_shift (L a : ℂ) : gaussian L (a + 1) = gaussian L a := by
  unfold gaussian
  have same (j : ℤ) : gaussianTerm L (a + 1) j = gaussianTerm L a (j + 1) := by
    unfold gaussianTerm
    push_cast
    congr 1
    ring
  rw [tsum_congr same]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq _

theorem gaussian_zero_duplication {L : ℂ} (negative : L.re < 0) :
    gaussian L 0 ^ 2 = gaussian (2 * L) 0 ^ 2 + gaussian (2 * L) (1 / 2) ^ 2 := by
  simpa only [zero_add, pow_two] using gaussian_square negative 0

theorem gaussian_half_duplication {L : ℂ} (negative : L.re < 0) :
    gaussian L (1 / 2) ^ 2 = 2 * gaussian (2 * L) (1 / 2) * gaussian (2 * L) 0 := by
  have h := gaussian_square negative (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) + 1 / 2 = 0 + 1 by norm_num, gaussian_shift] at h
  rw [h]
  ring

/-- The alternating companion (theta4 in the first convention). -/
def gaussianTwistTerm (L : ℂ) (j : ℤ) : ℂ := (-1 : ℂ) ^ j * gaussianTerm L 0 j

def gaussianTwist (L : ℂ) : ℂ := ∑' j : ℤ, gaussianTwistTerm L j

/-- The odd parity class acquires a minus sign. This is the difference
of squared theta constants that is used to show lambda ≠ 1. -/
theorem gaussian_twist_duplication {L : ℂ} (negative : L.re < 0) :
    gaussianTwist L ^ 2 = gaussian (2 * L) 0 ^ 2 - gaussian (2 * L) (1 / 2) ^ 2 := by
  let f : ℤ × ℤ → ℂ := fun p => gaussianTwistTerm L p.1 * gaussianTwistTerm L p.2
  let g : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) → ℂ := f ∘ paritySplit.symm
  have doubled : (2 * L).re < 0 := by
    simpa [Complex.mul_re] using (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) negative)
  have normTwist : Summable (fun j : ℤ => ‖gaussianTwistTerm L j‖) := by
    simpa [gaussianTwistTerm, norm_mul, norm_zpow] using summable_norm_gaussianTerm negative 0
  have left (p : ℤ × ℤ) : g (.inl p) =
      gaussianTerm (2 * L) 0 p.1 * gaussianTerm (2 * L) 0 p.2 := by
    rcases p with ⟨m, n⟩
    change gaussianTwistTerm L (m + n) * gaussianTwistTerm L (m - n) = _
    have even : Even (m + n + (m - n)) := ⟨m, by ring⟩
    have sg : (-1 : ℂ) ^ (m + n) * (-1 : ℂ) ^ (m - n) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), even.neg_one_zpow]
    calc
      _ = ((-1 : ℂ) ^ (m + n) * (-1 : ℂ) ^ (m - n)) *
          (gaussianTerm L 0 (m + n) * gaussianTerm L 0 (m - n)) := by unfold gaussianTwistTerm; ring
      _ = _ := by
        rw [sg, one_mul, gaussianTerm, gaussianTerm, gaussianTerm, gaussianTerm,
          ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        congr 1
        ring
  have right (p : ℤ × ℤ) : g (.inr p) =
      -(gaussianTerm (2 * L) (1 / 2) p.1 * gaussianTerm (2 * L) (1 / 2) p.2) := by
    rcases p with ⟨m, n⟩
    change gaussianTwistTerm L (m + n + 1) * gaussianTwistTerm L (m - n) = _
    have odd : Odd (m + n + 1 + (m - n)) := ⟨m, by ring⟩
    have sg : (-1 : ℂ) ^ (m + n + 1) * (-1 : ℂ) ^ (m - n) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), odd.neg_one_zpow]
    calc
      _ = ((-1 : ℂ) ^ (m + n + 1) * (-1 : ℂ) ^ (m - n)) *
          (gaussianTerm L 0 (m + n + 1) * gaussianTerm L 0 (m - n)) := by unfold gaussianTwistTerm; ring
      _ = _ := by
        rw [sg, neg_one_mul, gaussianTerm, gaussianTerm, gaussianTerm, gaussianTerm,
          ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        congr 2
        ring
  have leftSum : HasSum (g ∘ Sum.inl) (gaussian (2 * L) 0 * gaussian (2 * L) 0) := by
    rw [show g ∘ Sum.inl = (fun p : ℤ × ℤ => gaussianTerm (2 * L) 0 p.1 *
      gaussianTerm (2 * L) 0 p.2) from funext left]
    exact gaussianProduct_hasSum doubled 0 0
  have rightSum : HasSum (g ∘ Sum.inr) (-(gaussian (2 * L) (1 / 2) * gaussian (2 * L) (1 / 2))) := by
    rw [show g ∘ Sum.inr = (fun p : ℤ × ℤ => -(gaussianTerm (2 * L) (1 / 2) p.1 *
      gaussianTerm (2 * L) (1 / 2) p.2)) from funext right]
    exact (gaussianProduct_hasSum doubled (1 / 2) (1 / 2)).neg
  have h : HasSum g (gaussianTwist L * gaussianTwist L) :=
    paritySplit.symm.hasSum_iff.mpr
      (normTwist.of_norm.hasSum.mul normTwist.of_norm.hasSum
        (summable_mul_of_summable_norm normTwist normTwist))
  rw [pow_two, pow_two, pow_two, sub_eq_add_neg]
  exact h.unique (leftSum.sum rightSum)

end
end KiwiLean.R400.ThetaDuplication

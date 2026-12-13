import KiwiLean.R001.CharacterSpan
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The even Bernoulli character moments for the weighted Ehrhart caps. -/

namespace KiwiLean.R001

open scoped BigOperators Real
open Complex

variable {N : ℕ} [NeZero N]
local notation "G" => (ZMod N)ˣ

/-- Rational Bernoulli samples at the canonical representatives of the residues. -/
noncomputable def bernoulliSample (b : ℕ) (k : ZMod N) : ℚ :=
  (Polynomial.bernoulli b).eval ((k.val : ℚ) / N)

private theorem dft_bilinear (f g : ZMod N → ℂ) :
    (∑ k, g k * ZMod.dft f k) = ∑ k, (ZMod.dft g k) * f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm k j]
  ring

private theorem hurwitz_even_sample (m : ℕ) (hm : 0 < m) (k : ZMod N) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle k) (1 - 2 * m) =
      -(1 / (2 * m) : ℂ) * (bernoulliSample (2 * m) k : ℂ) := by
  rw [ZMod.toAddCircle_apply]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hk : (k.val : ℝ) / N ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast k.val_lt.le)⟩
  have h := HurwitzZeta.hurwitzZeta_neg_nat (k := 2*m-1) (by omega) hk
  have hm' : 1 ≤ 2*m := by omega
  have ha : 2*m-1+1 = 2*m := by omega
  have hc : -((2*m-1 : ℕ) : ℂ) = 1 - 2 * m := by
    rw [Nat.cast_sub hm']
    push_cast
    ring
  have hd : ((2*m-1 : ℕ) : ℂ) + 1 = 2*m := by
    linear_combination -hc
  rw [hc, hd, ha] at h
  rw [h]
  have hh : (↑((k.val : ℚ) / N) : ℂ) = ↑((k.val : ℝ) / N) := by
    simp only [Rat.cast_div, Rat.cast_natCast, ofReal_div, ofReal_natCast]
  have hh' : (algebraMap ℚ ℂ) ((k.val : ℚ) / N) = ↑((k.val : ℝ) / N) := hh
  change _ = _ * (algebraMap ℚ ℂ) ((Polynomial.bernoulli (2*m)).eval ((k.val : ℚ) / N))
  rw [← Polynomial.eval_map_apply, hh', neg_div]

private theorem LFunction_even_sample (f : ZMod N → ℂ) (m : ℕ) (hm : 0 < m) :
    ZMod.LFunction f (1 - 2 * m) =
      ((N : ℂ) ^ (-(1 - 2*m : ℂ)) * (-(1 / (2*m)))) *
        ∑ k, f k * (bernoulliSample (2*m) k : ℂ) := by
  simp only [ZMod.LFunction, hurwitz_even_sample m hm]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem LFunction_dft_even_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ.Even)
    (m : ℕ) (hm : 0 < m) :
    ZMod.LFunction (ZMod.dft (χ : ZMod N → ℂ)) (1 - 2*m) ≠ 0 := by
  have hreal : (1 : ℝ) < 2 * m := by exact_mod_cast (show 1 < 2*m by omega)
  have hs (n : ℕ) : (2 * m : ℂ) ≠ -(n : ℂ) := by
    intro hn
    have hh := congrArg Complex.re hn
    simp at hh
    have hz : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have he : (fun x ↦ ZMod.dft (χ : ZMod N → ℂ) (-x)) = ZMod.dft (χ : ZMod N → ℂ) :=
    funext ((ZMod.dft_even_iff).mpr hχ.to_fun)
  have hne : (2*m : ℂ) ≠ 1 := by exact_mod_cast (show 2*m ≠ 1 by omega)
  have hh := ZMod.LFunction_one_sub (ZMod.dft (χ : ZMod N → ℂ)) hs (Or.inr hne)
  rw [he, ZMod.dft_dft] at hh
  have hc : (fun x ↦ (N : ℂ) • χ (-x)) = (N : ℂ) • (χ : ZMod N → ℂ) := by
    funext x
    rw [Pi.smul_apply, hχ.to_fun x]
  have hsmul : ZMod.LFunction ((N : ℂ) • (χ : ZMod N → ℂ)) (2*m) =
      (N : ℂ) * DirichletCharacter.LFunction χ (2*m) := by
    simp only [DirichletCharacter.LFunction, ZMod.LFunction, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    ring
  have hphase₁ : π * I * (2 * m : ℂ) / 2 = m * (π * I) := by ring
  have hphase₂ : (-π : ℂ) * I * (2 * m : ℂ) / 2 = m * (-(π * I)) := by ring
  rw [hc, hsmul, hphase₁, hphase₂, exp_nat_mul, exp_nat_mul, exp_pi_mul_I, exp_neg_pi_mul_I,
    ← two_mul] at hh
  rw [hh]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL : DirichletCharacter.LFunction χ (2*m) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inr hne) (by simpa using hreal.le)
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hN))
      (cpow_ne_zero_iff.mpr (.inl (mul_ne_zero two_ne_zero hp)))) (Gamma_ne_zero hs))
    (mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero hN hL)))

private theorem sum_units_eq (f : ZMod N → ℂ) (h : ∀ a, ¬IsUnit a → f a = 0) :
    (∑ u : G, f (u : ZMod N)) = ∑ a : ZMod N, f a := by
  classical
  let e : G ≃ {a : ZMod N // IsUnit a} :=
    { toFun := fun u ↦ ⟨u, u.isUnit⟩
      invFun := fun a ↦ a.prop.unit
      left_inv := fun u ↦ Units.ext u.isUnit.unit_spec
      right_inv := fun a ↦ Subtype.ext a.prop.unit_spec }
  calc
    _ = ∑ a : {a : ZMod N // IsUnit a}, f a.val :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = _ := by
      have hz : (∑ a : {a : ZMod N // ¬IsUnit a}, f a.val) = 0 :=
        Finset.sum_eq_zero (fun a _ ↦ h a.val a.prop)
      simpa only [hz, add_zero] using Fintype.sum_subtype_add_sum_subtype IsUnit f

/-- Every positive even Bernoulli degree hits every even character, including
the trivial character needed for the signs of the averaged cap packages. -/
theorem bernoulliEven_moment_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ.Even)
    (m : ℕ) (hm : 0 < m) :
    orbitMoment χ (primitiveDFT (fun x ↦ (↑(exactOrder (bernoulliSample (2*m)) x) : ℂ))) ≠ 0 := by
  have he (u : G) : primitiveDFT (fun x ↦ (↑(exactOrder (bernoulliSample (2*m)) x) : ℂ)) u =
      ZMod.dft (fun x ↦ (bernoulliSample (2*m) x : ℂ)) (u : ZMod N) := by
    change ZMod.dft (fun x ↦ (↑(exactOrder (bernoulliSample (2*m)) x) : ℂ)) _ = _
    rw [dft_rational_exactOrder, ite_eq_left ((fullOrder_iff_unit _).mpr u.isUnit)]
  have hi : (χ⁻¹).Even := by
    change χ⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv']
    simp [show χ (-1) = 1 from hχ]
  have hv (u : G) : χ (↑u⁻¹ : ZMod N) = χ⁻¹ (u : ZMod N) := by
    rw [MulChar.inv_apply, Ring.inverse_unit]
  simp only [orbitMoment, he, charProfile, hv]
  rw [sum_units_eq (fun a ↦ χ⁻¹ a * ZMod.dft (fun x ↦ (bernoulliSample (2*m) x : ℂ)) a)
    (fun a ha ↦ by rw [MulChar.map_nonunit _ ha, zero_mul]),
    dft_bilinear]
  intro hz
  apply LFunction_dft_even_ne_zero χ⁻¹ hi m hm
  rw [LFunction_even_sample _ m hm, hz, mul_zero]

#print axioms bernoulliEven_moment_ne_zero

end KiwiLean.R001

import KiwiLean.R001.CharacterSpan
import KiwiLean.R001.OddHurwitz
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The Bernoulli character moments and the rational residue span for the weighted Ehrhart caps. -/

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

/-- The sum of a function supported on units can be taken over the units. -/
theorem sum_units_eq (f : ZMod N → ℂ) (h : ∀ a, ¬IsUnit a → f a = 0) :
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


/-- The degree-one sample with the midpoint convention at the sole discontinuity. -/
noncomputable def sawtoothSample (x : ZMod N) : ℚ :=
  (x.val : ℚ) / N - 1/2 + if x = 0 then 1/2 else 0

private noncomputable def ramp (x : ZMod N) : ℂ := (x.val : ℂ) / N

private noncomputable def spike (a x : ZMod N) : ℂ := if x = a then 1 else 0

private theorem ramp_sub (hN : 1 < N) (x : ZMod N) :
    ramp (x + 1) - ramp x = (1 : ℂ) / N - spike (-1) x := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he : (-1 : ZMod N).val + 1 = N := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    subst N
    rw [ZMod.val_neg_one]
  by_cases hx : x = -1
  · subst x
    simp only [neg_add_cancel, ramp, ZMod.val_zero, Nat.cast_zero, zero_div, zero_sub, spike,
      ite_true]
    have h' : (↑((-1 : ZMod N).val) : ℂ) + 1 = N := by exact_mod_cast he
    field_simp [hn]
    linear_combination -h'
  · have hlt : x.val + 1 < N := by
      have hh := x.val_lt
      by_contra! h
      have : x.val = (-1 : ZMod N).val := by omega
      exact hx (ZMod.val_injective N this)
    have hval : (x + 1).val = x.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt hlt]
    simp only [ramp, hval, Nat.cast_add, Nat.cast_one, spike, ite_eq_right hx, sub_zero]
    ring

private theorem dft_spike (a k : ZMod N) :
    ZMod.dft (spike a) k = ZMod.stdAddChar (-(a * k)) := by
  simp [ZMod.dft_apply, smul_eq_mul, spike, mul_ite]

private theorem dft_const_nonzero (c : ℂ) (k : ZMod N) (hk : k ≠ 0) :
    ZMod.dft (fun _ : ZMod N ↦ c) k = 0 := by
  have hw : ZMod.stdAddChar k ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one]
    exact fun h ↦ hk (ZMod.injective_stdAddChar h)
  have hh := dft_shift (fun _ : ZMod N ↦ c) 1 k
  rw [one_mul] at hh
  exact eq_zero_of_mul_eq_self_left hw hh.symm

private theorem dft_ramp (hN : 1 < N) (k : ZMod N) (hk : k ≠ 0) :
    ZMod.dft (ramp (N := N)) k =
      ZMod.stdAddChar k / (1 - ZMod.stdAddChar k) := by
  have hw : ZMod.stdAddChar k ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one]
    exact fun h ↦ hk (ZMod.injective_stdAddChar h)
  have he : (fun x : ZMod N ↦ ramp (x+1)) - ramp =
      (fun _ : ZMod N ↦ (1 : ℂ)/N) - spike (-1) := funext (ramp_sub hN)
  have hh := congrArg (fun f : ZMod N → ℂ ↦ ZMod.dft f k) he
  simp only [map_sub, Pi.sub_apply, dft_shift, one_mul, dft_const_nonzero _ k hk,
    dft_spike, neg_mul, one_mul, neg_neg, zero_sub] at hh
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hw))).mpr
  linear_combination -hh

/-- At every nonzero frequency the midpoint sawtooth has the exact cotangent transform. -/
theorem dft_sawtooth (hN : 1 < N) (k : ZMod N) (hk : k ≠ 0) :
    ZMod.dft (fun x ↦ (sawtoothSample x : ℂ)) k =
      Complex.I * cot (π * ((k.val : ℂ) / N)) / 2 := by
  have hw : ZMod.stdAddChar k ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one]
    exact fun h ↦ hk (ZMod.injective_stdAddChar h)
  have he : (fun x : ZMod N ↦ (sawtoothSample x : ℂ)) =
      ramp - (fun _ : ZMod N ↦ 1/2) + (1/2 : ℂ) • spike 0 := by
    funext x
    simp only [sawtoothSample, ramp, spike, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    split <;> simp
  rw [he, map_add, map_sub, map_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dft_const_nonzero _ k hk, dft_spike, zero_mul, neg_zero, AddChar.map_zero_eq_one,
    sub_zero, mul_one, dft_ramp hN k hk, cot_pi_eq_exp_ratio]
  have harg : 2 * π * I * ((k.val : ℂ) / N) = 2 * π * I * (k.val : ℂ) / N := by ring
  have hstd : exp (2 * π * I * (k.val : ℂ) / N) = ZMod.stdAddChar k := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [harg, hstd]
  field_simp [sub_ne_zero.mpr (Ne.symm hw), I_ne_zero]
  ring

#print axioms dft_sawtooth


/-- The odd sawtooth hits every odd character. Pairing the Hurwitz series gives
the boundary formula at one without assuming absolute convergence there. -/
theorem sawtooth_moment_ne_zero (hN : 1 < N) (χ : DirichletCharacter ℂ N) (hχ : χ.Odd) :
    orbitMoment χ (primitiveDFT (fun x ↦ (↑(exactOrder sawtoothSample x) : ℂ))) ≠ 0 := by
  let : Fact (1 < N) := ⟨hN⟩
  have he (u : G) : primitiveDFT (fun x ↦ (↑(exactOrder sawtoothSample x) : ℂ)) u =
      ZMod.dft (fun x ↦ (sawtoothSample x : ℂ)) (u : ZMod N) := by
    change ZMod.dft (fun x ↦ (↑(exactOrder sawtoothSample x) : ℂ)) _ = _
    rw [dft_rational_exactOrder, ite_eq_left ((fullOrder_iff_unit _).mpr u.isUnit)]
  have hi : (χ⁻¹).Odd := by
    change χ⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv']
    simp [show χ (-1) = -1 from hχ]
  have hv (u : G) : χ (↑u⁻¹ : ZMod N) = χ⁻¹ (u : ZMod N) := by
    rw [MulChar.inv_apply, Ring.inverse_unit]
  simp only [orbitMoment, he, charProfile, hv]
  rw [sum_units_eq (fun a ↦ χ⁻¹ a * ZMod.dft (fun x ↦ (sawtoothSample x : ℂ)) a)
    (fun a ha ↦ by rw [MulChar.map_nonunit _ ha, zero_mul])]
  have hterms (a : ZMod N) :
      χ⁻¹ a * ZMod.dft (fun x ↦ (sawtoothSample x : ℂ)) a =
      (I / π) * (χ⁻¹ a * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle a) 1) := by
    by_cases ha : a = 0
    · rw [ha, MulChar.map_nonunit _ (not_isUnit_zero), zero_mul, zero_mul, mul_zero]
    · have hpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
      have ha' : (a.val : ℝ) / N ∈ Set.Ioo 0 1 :=
        ⟨div_pos (by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha)) hpos,
        (div_lt_one hpos).mpr (by exact_mod_cast a.val_lt)⟩
      rw [dft_sawtooth hN a ha, ZMod.toAddCircle_apply, hurwitzOdd_at_one_eq_cot _ ha']
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hπ]
  simp only [hterms, ← Finset.mul_sum]
  have hne : χ⁻¹ ≠ 1 := by
    intro heq
    have hc : χ⁻¹ (-1 : ZMod N) = -1 := hi
    have hc' : (1 : DirichletCharacter ℂ N) (-1) = 1 :=
      MulChar.one_apply (isUnit_one.neg)
    rw [heq, hc'] at hc
    have hh := congrArg Complex.re hc
    norm_num at hh
  have hL := DirichletCharacter.LFunction_apply_one_ne_zero (χ := χ⁻¹) hne
  change ZMod.LFunction (χ⁻¹ : DirichletCharacter ℂ N) 1 ≠ 0 at hL
  rw [ZMod.LFunction_def_odd hi.to_fun] at hL
  exact mul_ne_zero (div_ne_zero I_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    (right_ne_zero_of_mul hL)

#print axioms sawtooth_moment_ne_zero

private theorem sawtooth_as_bernoulli (x : ZMod N) :
    (sawtoothSample x : ℂ) = (bernoulliSample 1 x : ℂ) + (1/2 : ℂ) * spike 0 x := by
  simp only [sawtoothSample, bernoulliSample, Polynomial.bernoulli_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Rat.cast_add, Rat.cast_sub, Rat.cast_inv,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, spike, one_div]
  split <;> simp

/-- The actual, unmodified Bernoulli polynomial of degree one has the same
nonzero odd character moments as its midpoint version. -/
theorem bernoulliOne_moment_ne_zero (hN : 1 < N) (χ : DirichletCharacter ℂ N) (hχ : χ.Odd) :
    orbitMoment χ (primitiveDFT (fun x ↦ (↑(exactOrder (bernoulliSample 1) x) : ℂ))) ≠ 0 := by
  have hne : χ⁻¹ ≠ 1 := by
    intro heq
    have hc : χ⁻¹ (-1 : ZMod N) = -1 := by
      rw [MulChar.inv_apply_eq_inv']
      simp [show χ (-1) = -1 from hχ]
    have hc' : (1 : DirichletCharacter ℂ N) (-1) = 1 :=
      MulChar.one_apply (isUnit_one.neg)
    rw [heq, hc'] at hc
    have hh := congrArg Complex.re hc
    norm_num at hh
  have hz : (∑ u : G, charProfile χ u⁻¹) = 0 := by
    have hv (u : G) : charProfile χ u⁻¹ = χ⁻¹ (u : ZMod N) := by
      change χ (↑u⁻¹ : ZMod N) = χ⁻¹ (u : ZMod N)
      rw [MulChar.inv_apply, Ring.inverse_unit]
    simp only [hv]
    rw [sum_units_eq (χ⁻¹ : DirichletCharacter ℂ N) (fun a ha ↦ MulChar.map_nonunit _ ha)]
    exact MulChar.sum_eq_zero_of_ne_one hne
  have he (f : ZMod N → ℚ) (u : G) :
      primitiveDFT (fun x ↦ (↑(exactOrder f x) : ℂ)) u =
        ZMod.dft (fun x ↦ (f x : ℂ)) (u : ZMod N) := by
    change ZMod.dft (fun x ↦ (↑(exactOrder f x) : ℂ)) _ = _
    rw [dft_rational_exactOrder, ite_eq_left ((fullOrder_iff_unit _).mpr u.isUnit)]
  have hs : (fun x : ZMod N ↦ (sawtoothSample x : ℂ)) =
      (fun x ↦ (bernoulliSample 1 x : ℂ)) + (1/2 : ℂ) • spike 0 :=
    funext sawtooth_as_bernoulli
  have hold := sawtooth_moment_ne_zero hN χ hχ
  simp only [orbitMoment, he, hs, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dft_spike, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hz, zero_mul, add_zero] at hold
  simpa only [orbitMoment, he] using hold

/-- The first two actual Bernoulli polynomial samples, under unit dilations,
span the full rational exact-order space. -/
theorem actual_bernoulli_pair_spans (hN : 1 < N) (g : ZMod N → ℚ) :
    exactOrder g ∈ Submodule.span ℚ (Set.range (fun p : Bool × G ↦
      exactOrder (fun x ↦ bernoulliSample (if p.1 then 1 else 2) ((p.2 : ZMod N) * x)))) := by
  apply exactOrder_mem_span_of_moments (F := fun b : Bool ↦
    bernoulliSample (if b then 1 else 2))
  intro χ
  rcases χ.even_or_odd with h | h
  · exact ⟨false, by simpa using bernoulliEven_moment_ne_zero χ h 1 (by decide)⟩
  · exact ⟨true, by simpa using bernoulliOne_moment_ne_zero hN χ h⟩

#print axioms actual_bernoulli_pair_spans

end KiwiLean.R001

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

/-!
The endpoint value of the odd Hurwitz zeta function used by the sawtooth cap.
The terms must be paired before passing to the boundary of absolute convergence.
-/

namespace KiwiLean.R001

open Filter Set Complex
open scoped Topology Real

private noncomputable def paired (a t : ℝ) (n : ℕ) : ℝ :=
  ((n + a) ^ (-t) - (n + 1 - a) ^ (-t)) / 2

private theorem paired_bound (a t : ℝ) (ha : a ∈ Ioo 0 1) (ht : t ∈ Icc 1 2)
    (n : ℕ) : ‖paired a t (n+1)‖ ≤ 1 / ((n : ℝ)+1)^2 := by
  let s : Set ℝ := Icc ((n : ℝ)+1) ((n : ℝ)+2)
  have hlo : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos (x : ℝ) (hx : x ∈ s) : 0 < x := by exact zero_lt_one.trans_le (hlo.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ s) :
      HasDerivAt (fun y : ℝ ↦ y ^ (-t)) ((-t) * x ^ (-t-1)) x :=
    Real.hasDerivAt_rpow_const (.inl (hpos x hx).ne')
  have hb (x : ℝ) (hx : x ∈ s) : ‖(-t) * x ^ (-t-1)‖ ≤ 2 / ((n : ℝ)+1)^2 := by
    have hh : x ^ (-t-1) ≤ ((n : ℝ)+1)^(-2 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (hlo.trans hx.1) (by linarith [ht.1])).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by norm_num))
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by linarith [ht.1]),
      Real.norm_of_nonneg (Real.rpow_nonneg (hpos x hx).le _)]
    calc
      _ ≤ 2 * ((n : ℝ)+1)^(-2 : ℝ) :=
        mul_le_mul ht.2 hh (Real.rpow_nonneg (hpos x hx).le _) (by norm_num)
      _ = _ := by rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]
  have h₁ : (n : ℝ)+1+a ∈ s := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h₂ : (n : ℝ)+1+1-a ∈ s := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hl := (convex_Icc ((n : ℝ)+1) ((n : ℝ)+2)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hd x hx).differentiableAt) (fun x hx ↦ (hd x hx).deriv ▸ hb x hx) h₂ h₁
  have hdist : ‖((n : ℝ)+1+a)-((n : ℝ)+1+1-a)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ha.1, ha.2]
  rw [paired, Nat.cast_add, Nat.cast_one, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_div_of_nonneg_right hl (by norm_num)).trans
  calc
    _ ≤ (2 / ((n : ℝ)+1)^2 * 1) / 2 := by gcongr
    _ = _ := by ring

private theorem paired_complex (a t : ℝ) (ha : a ∈ Ioo 0 1) (n : ℕ) :
    (paired a t n : ℂ) = (1 / (n + a : ℂ) ^ (t : ℂ) -
        1 / (n + 1 - a : ℂ) ^ (t : ℂ)) / 2 := by
  have h₁ : 0 ≤ (n : ℝ) + a := add_nonneg (Nat.cast_nonneg n) ha.1.le
  have h₂ : 0 ≤ (n : ℝ) + 1 - a := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
  simp only [paired, ofReal_div, ofReal_sub, ofReal_ofNat, Real.rpow_neg h₁, Real.rpow_neg h₂,
    ofReal_inv, ofReal_cpow h₁, ofReal_cpow h₂, ofReal_add, ofReal_natCast, ofReal_one, one_div]

set_option maxHeartbeats 600000 in
private theorem hurwitzOdd_at_one_eq_paired (a : ℝ) (ha : a ∈ Ioo 0 1) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1 =
      (∑' n : ℕ, (paired a 1 n : ℂ)) := by
  let l := 𝓝[Set.Ioi (1 : ℝ)] 1
  have : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hu : Tendsto (fun t : ℝ ↦ HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (t : ℂ)) l
      (𝓝 (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1)) := by
    have h : Continuous (fun t : ℝ ↦ HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (t : ℂ)) :=
      (HurwitzZeta.differentiable_hurwitzZetaOdd (a : UnitAddCircle)).continuous.comp continuous_ofReal
    simpa [ContinuousWithinAt, l] using h.continuousAt.continuousWithinAt (s := Set.Ioi (1 : ℝ)) (x := 1)
  have hb : ∀ᶠ t in l, t ∈ Icc 1 2 := by
    have hl : ∀ᶠ t in l, 1 < t := self_mem_nhdsWithin
    have hr : ∀ᶠ t in l, t < 2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hl, hr] with t ht ht'
    exact ⟨ht.le, ht'.le⟩
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  have hp (n : ℕ) : Tendsto (fun t : ℝ ↦ (paired a t n : ℂ)) l (𝓝 (paired a 1 n : ℂ)) := by
    have h₁ : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha.1
    have h₂ : 0 < (n : ℝ) + 1 - a := by linarith [ha.2, Nat.cast_nonneg (α := ℝ) n]
    have h : Continuous (fun t : ℝ ↦ (paired a t n : ℂ)) := by
      unfold paired
      simp only [Real.rpow_def_of_pos h₁, Real.rpow_def_of_pos h₂]
      fun_prop
    exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htail := tendsto_tsum_of_dominated_convergence hsum (fun n ↦ hp (n+1))
    (show ∀ᶠ t in l, ∀ n : ℕ, ‖(paired a t (n+1) : ℂ)‖ ≤ 1 / ((n : ℝ)+1)^2 from
      hb.mono (fun t ht n ↦ by simpa only [Complex.norm_real] using paired_bound a t ha ht n))
  have hb₁ (n : ℕ) : ‖(paired a 1 (n+1) : ℂ)‖ ≤ 1 / ((n : ℝ)+1)^2 := by
    rw [Complex.norm_real]
    exact paired_bound a 1 ha (by norm_num : (1 : ℝ) ∈ Icc 1 2) n
  have hs₁ : Summable (fun n : ℕ ↦ (paired a 1 (n+1) : ℂ)) :=
    Summable.of_norm_bounded hsum hb₁
  have hsfull : Summable (fun n : ℕ ↦ (paired a 1 n : ℂ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (paired a 1 n : ℂ)) 1).mp hs₁
  have hv := (hp 0).add htail
  have hEq : (fun t : ℝ ↦ HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) (t : ℂ)) =ᶠ[l]
      (fun t : ℝ ↦ (paired a t 0 : ℂ) + ∑' n : ℕ, (paired a t (n+1) : ℂ)) := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t in l, t ∈ Set.Ioi (1 : ℝ))] with t ht
    have hs := (HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc
      ⟨ha.1.le, ha.2.le⟩ (s := (t : ℂ)) (by simpa using ht) :
      HasSum _ (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) ↑t))
    have ht' := hs.congr_fun (fun n ↦ (paired_complex a t ha n))
    rw [← ht'.tsum_eq, ← ht'.summable.sum_add_tsum_nat_add 1]
    simp
  have he := tendsto_nhds_unique (hu.congr' hEq) hv
  rw [he, ← hsfull.sum_add_tsum_nat_add 1]
  simp

#print axioms hurwitzOdd_at_one_eq_paired


/-- The paired endpoint series is exactly the cotangent partial fraction formula. -/
theorem hurwitzOdd_at_one_eq_cot (a : ℝ) (ha : a ∈ Ioo 0 1) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 1 =
      π * cot (π * (a : ℂ)) / 2 := by
  have haz : (a : ℂ) ∈ integerComplement := by
    rw [mem_integerComplement_iff]
    rintro ⟨z, hz⟩
    have hz' : (z : ℝ) = a := by simpa using congrArg Complex.re hz
    have h₁ : 0 < z := by exact_mod_cast (hz' ▸ ha.1)
    have h₂ : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by rw [hz']; exact ha.2)
    omega
  have hr : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, cotTerm (a : ℂ) j) atTop
      (𝓝 (π * cot (π * (a : ℂ)) - 1 / (a : ℂ))) :=
    tendsto_logDeriv_euler_cot_sub haz
  let v (n : ℕ) : ℂ := 1 / ((n : ℂ) + a)
  have ht : Tendsto v atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hinv := tendsto_inv_atTop_zero.comp h
    convert (continuous_ofReal.continuousAt.tendsto.comp hinv) using 1
    · funext n
      simp [v, Function.comp_apply, one_div]
  have htel (n : ℕ) : (∑ j ∈ Finset.range n, (v j - v (j+1))) = v 0 - v n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; abel
  have hterm (n : ℕ) : (paired a 1 n : ℂ) =
      (cotTerm (a : ℂ) n + (v n - v (n+1))) / 2 := by
    have e : (a : ℂ) - (↑n + 1) = -(↑n + 1 - (a : ℂ)) := by ring
    have e' : (a : ℂ) + (↑n + 1) = ↑n + 1 + (a : ℂ) := by ring
    rw [paired_complex a 1 ha, ofReal_one, cpow_one, cpow_one]
    simp only [cotTerm, v, Nat.cast_add, Nat.cast_one, e, e', one_div, inv_neg]
    ring
  have hlim : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (paired a 1 j : ℂ)) atTop
      (𝓝 (π * cot (π * (a : ℂ)) / 2)) := by
    have hh := (hr.add ((tendsto_const_nhds (x := v 0)).sub ht)).div_const (2 : ℂ)
    simp only [sub_zero, v, Nat.cast_zero, zero_add, sub_add_cancel] at hh
    convert hh using 1
    funext n
    simp only [hterm, ← Finset.sum_div, Finset.sum_add_distrib, htel, v, Nat.cast_zero, zero_add]
  have hsum : Summable (fun n : ℕ ↦ (paired a 1 n : ℂ)) := by
    apply (summable_nat_add_iff 1).mp
    have hb : Summable (fun n : ℕ ↦ 1 / ((n : ℝ)+1)^2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
    have hbound (n : ℕ) : ‖(paired a 1 (n+1) : ℂ)‖ ≤ 1 / ((n : ℝ)+1)^2 := by
      rw [Complex.norm_real]
      exact paired_bound a 1 ha (by norm_num : (1 : ℝ) ∈ Icc 1 2) n
    exact Summable.of_norm_bounded hb hbound
  rw [hurwitzOdd_at_one_eq_paired a ha, (hsum.hasSum_iff_tendsto_nat.mpr hlim).tsum_eq]

#print axioms hurwitzOdd_at_one_eq_cot

end KiwiLean.R001

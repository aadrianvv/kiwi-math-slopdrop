module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-! Absolute convergence and numerical shell bounds for the shifted frequency sums. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset

noncomputable def quarterRadius (a : ℤ × ℤ) : ℝ :=
  Real.sqrt (((a.1 : ℝ) - 1/4)^2 + ((a.2 : ℝ) - 1/4)^2)

noncomputable def eighthRadius (a : ℤ × ℤ) : ℝ :=
  Real.sqrt (((a.1 : ℝ)/4 + 1/8)^2 + ((a.2 : ℝ)/4 + 1/8)^2)

private noncomputable def halfRadius (a : ℤ × ℤ) : ℝ :=
  Real.sqrt (((a.1 : ℝ) + 1/2)^2 + ((a.2 : ℝ) + 1/2)^2)

private def box (δ h : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(h : ℤ) - δ) h) ×ˢ (Icc (-(h : ℤ) - δ) h)

private def shell (δ h : ℕ) : Finset (ℤ × ℤ) :=
  match h with
  | 0 => box δ 0
  | h+1 => box δ (h+1) \ box δ h

private theorem box_mono (δ : ℕ) : Monotone (box δ) := by
  intro h k hhk a ha
  simp only [box, mem_product, mem_Icc] at ha ⊢
  omega

private theorem card_box (δ h : ℕ) : (box δ h).card = (2*h+δ+1)^2 := by
  rw [box, card_product, Int.card_Icc, sq]
  have hcast : ((h : ℤ) + 1 - (-(h : ℤ)-(δ : ℤ))).toNat = 2*h+δ+1 := by omega
  rw [hcast]

private theorem card_shell_zero (δ : ℕ) : (shell δ 0).card = (δ+1)^2 := by
  simp [shell, card_box]

private theorem card_shell_pos (δ h : ℕ) (hh : 0 < h) :
    (shell δ h).card = 8*h+4*δ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  simp only [shell, card_sdiff_of_subset (box_mono δ (Nat.le_succ k)), card_box, Nat.succ_eq_add_one]
  have hp : (2*(k+1)+δ+1)^2 = (2*k+δ+1)^2 + (8*(k+1)+4*δ) := by ring
  omega

private theorem sum_le_of_shells {δ : ℕ} {f : ℤ×ℤ → ℝ} {C : ℝ} {b : ℕ → ℝ}
    (hf : 0 ≤ f) (hb : ∀ h, (∑ a ∈ shell δ h, f a) ≤ b h)
    (hbound : ∀ R, (∑ h ∈ range (R+1), b h) ≤ C) :
    (Summable f) ∧ (∑' a, f a) ≤ C := by
  have hbox : ∀ R, (∑ a ∈ box δ R, f a) ≤ ∑ h ∈ range (R+1), b h := by
    intro R
    induction R with
    | zero => simpa [shell] using hb 0
    | succ R ih =>
      rw [sum_range_succ]
      have hs := sum_sdiff (box_mono δ (Nat.le_succ R)) (f := f)
      have hB := hb (R+1)
      change (∑ a ∈ box δ (R+1) \ box δ R, f a) ≤ b (R+1) at hB
      linarith
  have hfinite (s : Finset (ℤ×ℤ)) : (∑ a ∈ s, f a) ≤ C := by
    let R := s.sup (fun a => max a.1.natAbs a.2.natAbs)
    have hs : s ⊆ box δ R := by
      intro a ha
      have hR : max a.1.natAbs a.2.natAbs ≤ R := le_sup (f := fun a => max a.1.natAbs a.2.natAbs) ha
      have ha1 := le_max_left a.1.natAbs a.2.natAbs
      have ha2 := le_max_right a.1.natAbs a.2.natAbs
      simp only [box, mem_product, mem_Icc]
      omega
    exact (sum_le_sum_of_subset_of_nonneg hs fun a _ _ => hf a).trans ((hbox R).trans (hbound R))
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

set_option maxHeartbeats 1000000 in
private theorem pSeries_from_one {p : ℝ} (hp : p < -1) :
    (Summable fun h : ℕ => ((h+1 : ℕ) : ℝ)^p) ∧
      (∑' h : ℕ, ((h+1 : ℕ) : ℝ)^p) ≤ 1 - 1/(p+1) := by
  let f : ℝ → ℝ := fun x => x^p
  have ha : AntitoneOn f (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y _hy hxy
    have hx' : (1:ℝ) ≤ x := by simpa only [Nat.cast_one] using (Set.mem_Ici.mp hx)
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx') hxy (by linarith)
  have hi : MeasureTheory.IntegrableOn f (Set.Ioi ((1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hp (by norm_num)
  have hn : ∀ x ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ f x := fun x hx =>
    Real.rpow_nonneg ((show (0:ℝ) ≤ ((1:ℕ):ℝ) by norm_num).trans (Set.mem_Ioi.mp hx).le) _
  have hs : Summable (fun h : ℕ => ((h+1 : ℕ) : ℝ)^p) :=
    (summable_nat_add_iff (f := fun h : ℕ => f h) 1).2
      (ha.summable_of_integrableOn_Ioi (N := 1) hi hn)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add]
  have ht := ha.tsum_comp_add_le_integral 1 hi hn
  rw [integral_Ioi_rpow_of_lt hp (by norm_num)] at ht
  norm_num only [Nat.cast_one, Real.one_rpow] at ht
  simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow]
  have hq : (∑' h : ℕ, ((h+1+1 : ℕ) : ℝ)^p) ≤ -(1:ℝ)/(p+1) := ht
  simpa only [neg_div, sub_eq_add_neg] using add_le_add (le_refl (1:ℝ)) hq

private theorem sum_shell_bounds {p K c : ℝ} (hp : p < -1) (hK : 0 ≤ K) (R : ℕ) :
    (∑ h ∈ range (R+1), (if h=0 then c else K*(h:ℝ)^p)) ≤
      c + K*(1-1/(p+1)) := by
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true, ← mul_sum]
  have hs := pSeries_from_one hp
  have hS := hs.1.sum_le_tsum (range R) (fun i _ => Real.rpow_nonneg (by positivity) p)
  have hh := mul_le_mul_of_nonneg_left (hS.trans hs.2) hK
  linarith only [hh]

private theorem radius_sq_lower {x y t : ℝ} (ht : 0 ≤ t) (h : x ≤ -t ∨ t ≤ x ∨ y ≤ -t ∨ t ≤ y) :
    t ≤ Real.sqrt (x^2+y^2) := by
  apply Real.le_sqrt_of_sq_le
  rcases h with h|h|h|h
  · have hm := mul_nonneg (show 0 ≤ -x-t by linarith only [h]) (show 0 ≤ -x+t by linarith only [h,ht])
    nlinarith only [hm, sq_nonneg y]
  · have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+t by linarith only [h,ht])
    nlinarith only [hm, sq_nonneg y]
  · have hm := mul_nonneg (show 0 ≤ -y-t by linarith only [h]) (show 0 ≤ -y+t by linarith only [h,ht])
    nlinarith only [hm, sq_nonneg x]
  · have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y+t by linarith only [h,ht])
    nlinarith only [hm, sq_nonneg x]

private theorem shell_boundary {δ h : ℕ} {a : ℤ×ℤ} (hh : 0 < h) (ha : a ∈ shell δ h) :
    a.1 ≤ -(h:ℤ)-δ ∨ (h:ℤ) ≤ a.1 ∨ a.2 ≤ -(h:ℤ)-δ ∨ (h:ℤ) ≤ a.2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  simp only [shell, mem_sdiff, box, mem_product, mem_Icc] at ha
  omega

private theorem quarter_shell_lower {h : ℕ} {a : ℤ×ℤ} (hh : 0 < h) (ha : a ∈ shell 0 h) :
    (3/4:ℝ)*(h:ℝ) ≤ quarterRadius a := by
  have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
  apply radius_sq_lower (by positivity)
  rcases shell_boundary hh ha with ha|ha|ha|ha
  · left
    have ht : (a.1:ℝ) ≤ -(h:ℝ) := by exact_mod_cast (show a.1 ≤ -(h:ℤ) by simpa using ha)
    linarith only [ht,h₁]
  · right; left
    have ht : (h:ℝ) ≤ (a.1:ℝ) := by exact_mod_cast ha
    linarith only [ht,h₁]
  · right; right; left
    have ht : (a.2:ℝ) ≤ -(h:ℝ) := by exact_mod_cast (show a.2 ≤ -(h:ℤ) by simpa using ha)
    linarith only [ht,h₁]
  · right; right; right
    have ht : (h:ℝ) ≤ (a.2:ℝ) := by exact_mod_cast ha
    linarith only [ht,h₁]

private theorem half_shell_lower {h : ℕ} {a : ℤ×ℤ} (hh : 0 < h) (ha : a ∈ shell 1 h) :
    (h:ℝ)+1/2 ≤ halfRadius a := by
  have h₁ : (0:ℝ) ≤ h := by positivity
  apply radius_sq_lower (by linarith only [h₁])
  rcases shell_boundary hh ha with ha|ha|ha|ha
  · left
    have ht : (a.1:ℝ) ≤ -(h:ℝ)-1 := by exact_mod_cast ha
    linarith only [ht]
  · right; left
    have ht : (h:ℝ) ≤ (a.1:ℝ) := by exact_mod_cast ha
    linarith only [ht]
  · right; right; left
    have ht : (a.2:ℝ) ≤ -(h:ℝ)-1 := by exact_mod_cast ha
    linarith only [ht]
  · right; right; right
    have ht : (h:ℝ) ≤ (a.2:ℝ) := by exact_mod_cast ha
    linarith only [ht]

/-- The off-origin quarter-shifted lattice has the absolute bound used for the
nonprincipal Fourier contributions. -/
theorem quarter_off_weight_bound {e : ℝ} (he : 2 < e) :
    (Summable fun a : ℤ×ℤ => if a = (0,0) then 0 else (quarterRadius a)^(-e)) ∧
    (∑' a : ℤ×ℤ, if a = (0,0) then 0 else (quarterRadius a)^(-e)) ≤
      8*(4/3:ℝ)^e*(1+1/(e-2)) := by
  let K : ℝ := 8*(4/3:ℝ)^e
  let f : ℤ×ℤ → ℝ := fun a => if a = (0,0) then 0 else (quarterRadius a)^(-e)
  change Summable f ∧ _
  apply sum_le_of_shells (δ := 0) (b := fun h => if h=0 then 0 else K*(h:ℝ)^(1-e))
  · intro a
    dsimp only [f]
    split
    · rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · intro h
    by_cases hh : h = 0
    · subst h
      apply le_of_eq
      simp only [ite_true]
      apply sum_eq_zero
      intro a ha
      have hae : a = (0,0) := by simpa [shell,box] using ha
      simp [f,hae]
    · have hp : 0 < h := Nat.pos_of_ne_zero hh
      have hhr : 0 < (h:ℝ) := by exact_mod_cast hp
      simp only [hh, ite_false]
      calc
        _ ≤ ∑ a ∈ shell 0 h, ((3/4:ℝ)*(h:ℝ))^(-e) := by
          apply sum_le_sum
          intro a ha
          dsimp only [f]
          split
          · positivity
          · exact Real.rpow_le_rpow_of_nonpos (by positivity) (quarter_shell_lower hp ha) (by linarith)
        _ = K*(h:ℝ)^(1-e) := by
          rw [sum_const, nsmul_eq_mul, card_shell_pos _ _ hp, Real.mul_rpow (by norm_num) hhr.le]
          have hi : (3/4:ℝ)^(-e) = (4/3:ℝ)^e := by
            rw [Real.rpow_neg_eq_inv_rpow]
            congr 1
            norm_num
          rw [hi, show 1-e = (1:ℝ)+(-e) by ring, Real.rpow_add hhr, Real.rpow_one]
          simp [K]
          ring
  · intro R
    have hb := sum_shell_bounds (c := 0) (p := 1-e) (K := K) (by linarith) (by positivity) R
    convert hb using 1
    rw [zero_add, show 1-e+1 = -(e-2) by ring, div_neg, sub_neg_eq_add]

theorem quarter_weight_summable {e : ℝ} (he : 2 < e) :
    Summable fun a : ℤ×ℤ => (quarterRadius a)^(-e) := by
  have h₀ := (hasSum_ite_eq ((0,0) : ℤ×ℤ) ((quarterRadius (0,0))^(-e))).summable
  convert h₀.add (quarter_off_weight_bound he).1 using 1
  funext a
  by_cases ha : a = (0,0) <;> simp [ha]

private theorem shift_quarter_sq (z : ℤ) : (1/4:ℝ)^2 ≤ ((z:ℝ)-1/4)^2 := by
  by_cases hz : z ≤ 0
  · have hz' : (z:ℝ) ≤ 0 := by exact_mod_cast hz
    have hh := mul_nonneg (neg_nonneg.mpr hz') (show 0 ≤ 1/2-(z:ℝ) by linarith only [hz'])
    nlinarith only [hh]
  · have hz' : (1:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    have hh := mul_nonneg (show 0 ≤ (z:ℝ)-1/2 by linarith only [hz'])
      (show 0 ≤ (z:ℝ) by linarith only [hz'])
    nlinarith only [hh]

theorem quarterRadius_origin : quarterRadius (0,0) = Real.sqrt 2 / 4 := by
  calc
    _ = Real.sqrt ((1/4:ℝ)^2*2) := by
      unfold quarterRadius
      congr 1
      norm_num
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)]
      ring

theorem quarterRadius_min (a : ℤ×ℤ) : Real.sqrt 2 / 4 ≤ quarterRadius a := by
  rw [← quarterRadius_origin]
  apply Real.sqrt_le_sqrt
  norm_num
  nlinarith only [shift_quarter_sq a.1,shift_quarter_sq a.2]

theorem quarterRadius_pos (a : ℤ×ℤ) : 0 < quarterRadius a :=
  (show 0 < Real.sqrt 2 / 4 by positivity).trans_le (quarterRadius_min a)

private theorem shift_half_sq (z : ℤ) : (1/2:ℝ)^2 ≤ ((z:ℝ)+1/2)^2 := by
  by_cases hz : z < 0
  · have hz' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have hh := mul_nonneg (show 0 ≤ -(z:ℝ)-1 by linarith only [hz'])
      (show 0 ≤ -(z:ℝ) by linarith only [hz'])
    nlinarith only [hh]
  · have hz' : (0:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show 0 ≤ z by omega)
    have hh := mul_nonneg hz' (show 0 ≤ (z:ℝ)+1 by linarith only [hz'])
    nlinarith only [hh]

private theorem halfRadius_min (a : ℤ×ℤ) : Real.sqrt (1/2) ≤ halfRadius a := by
  apply Real.sqrt_le_sqrt
  nlinarith only [shift_half_sq a.1,shift_half_sq a.2]

private theorem eighthRadius_eq (a : ℤ×ℤ) : eighthRadius a = (1/4)*halfRadius a := by
  unfold eighthRadius halfRadius
  rw [show ((a.1:ℝ)/4+1/8)^2+((a.2:ℝ)/4+1/8)^2 =
    (1/4)^2*(((a.1:ℝ)+1/2)^2+((a.2:ℝ)+1/2)^2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)]

theorem eighthRadius_min (a : ℤ×ℤ) : Real.sqrt 2 / 8 ≤ eighthRadius a := by
  rw [eighthRadius_eq]
  calc
    _ = (1/4)*Real.sqrt (1/2) := by
      rw [show (1/2:ℝ) = (1/2)^2*2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (halfRadius_min a) (by norm_num)

theorem eighthRadius_pos (a : ℤ×ℤ) : 0 < eighthRadius a :=
  (show 0 < Real.sqrt 2 / 8 by positivity).trans_le (eighthRadius_min a)

private theorem half_center_weight : (Real.sqrt (1/2))^(-(5/2:ℝ)) ≤ 5/2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
    show 1/2 * -(5/2:ℝ) = -(5/4) by norm_num,
    Real.rpow_neg_eq_inv_rpow, show ((1/2:ℝ)⁻¹) = 2 by norm_num]
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num : 0 ≤ (5/2:ℝ))
    (by norm_num : 0 < (4:ℝ))).mp
  rw [← Real.rpow_mul (by norm_num), show (5/4:ℝ)*4 = (5:ℕ) by norm_num,
    show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

private theorem half_weight_bound :
    (Summable fun a : ℤ×ℤ => (halfRadius a)^(-(5/2:ℝ))) ∧
    (∑' a : ℤ×ℤ, (halfRadius a)^(-(5/2:ℝ))) ≤ 34 := by
  apply sum_le_of_shells (δ := 1) (b := fun h => if h=0 then 10 else 8*(h:ℝ)^(-(3/2:ℝ)))
  · intro a
    exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · intro h
    by_cases hh : h = 0
    · subst h
      simp only [ite_true]
      calc
        _ ≤ ∑ a ∈ shell 1 0, (5/2:ℝ) := by
          apply sum_le_sum
          intro a _
          exact (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (by norm_num))
            (halfRadius_min a) (by norm_num)).trans half_center_weight
        _ = 10 := by rw [sum_const, nsmul_eq_mul, card_shell_zero]; norm_num
    · have hp : 0 < h := Nat.pos_of_ne_zero hh
      have hhr : 0 < (h:ℝ) := by exact_mod_cast hp
      have hp' : 0 < (h:ℝ)+1/2 := by positivity
      simp only [hh, ite_false]
      calc
        _ ≤ ∑ a ∈ shell 1 h, ((h:ℝ)+1/2)^(-(5/2:ℝ)) := by
          apply sum_le_sum
          intro a ha
          exact Real.rpow_le_rpow_of_nonpos hp' (half_shell_lower hp ha) (by norm_num)
        _ = 8*((h:ℝ)+1/2)^(-(3/2:ℝ)) := by
          rw [sum_const, nsmul_eq_mul, card_shell_pos _ _ hp,
            show -(3/2:ℝ) = 1+(-(5/2:ℝ)) by norm_num, Real.rpow_add hp', Real.rpow_one]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hhr (by linarith) (by norm_num)) (by norm_num)
  · intro R
    have h := sum_shell_bounds (p := -(3/2:ℝ)) (K := 8) (c := 10) (by norm_num) (by norm_num) R
    norm_num at h ⊢
    exact h

/-- The sum over the actual odd-eighth frequencies is absolutely bounded by
`32 * 34`. -/
theorem odd_eighth_weight_bound :
    (Summable fun a : ℤ×ℤ => (eighthRadius a)^(-(5/2:ℝ))) ∧
    (∑' a : ℤ×ℤ, (eighthRadius a)^(-(5/2:ℝ))) ≤ 32*34 := by
  have hscale : (1/4:ℝ)^(-(5/2:ℝ)) = 32 := by
    rw [Real.rpow_neg_eq_inv_rpow, show ((1/4:ℝ)⁻¹) = 4 by norm_num,
      show (4:ℝ) = (2:ℝ)^(2:ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show ((2:ℕ):ℝ)* (5/2:ℝ) = (5:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hterm (a : ℤ×ℤ) : (eighthRadius a)^(-(5/2:ℝ)) = 32*(halfRadius a)^(-(5/2:ℝ)) := by
    rw [eighthRadius_eq, Real.mul_rpow (by norm_num : 0 ≤ (1/4:ℝ))
      (show 0 ≤ halfRadius a from Real.sqrt_nonneg _), hscale]
  simp_rw [hterm]
  refine ⟨half_weight_bound.1.mul_left _, ?_⟩
  rw [half_weight_bound.1.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left half_weight_bound.2 (by norm_num)

#print axioms quarter_off_weight_bound
#print axioms odd_eighth_weight_bound

end KiwiLean.Audit1_1

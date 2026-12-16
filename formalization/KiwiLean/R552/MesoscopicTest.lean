import KiwiLean.R552.LocalTestSolution
import KiwiLean.R552.Occupancy

/-! # The mesoscopic activity barriers in ABSOLUTE §1

The two estimates come from the finite minimum principle. The scale
condition used by the barriers is x d ≤ (1+x τ)²; in the application
τ²=d/x, so there is no separate analytic estimate hidden here.
-/

set_option autoImplicit false

open Set Finset
noncomputable section
namespace KiwiLean.R552

def testScale (x τ : ℝ) (i : ℕ) : ℝ := 1 + x*(τ+(i:ℝ))

private def natRow (D : ℕ) (x : ℝ) (c f : ℕ → ℝ) (i : ℕ) : ℝ :=
  c i*f i + ((D:ℝ)-i)*(f i-f (i+1)) + x*i*((i:ℝ)-1)*(f i-f (i-1))

private theorem natRow_compare {D : ℕ} {x : ℝ} (hx : 0 ≤ x)
    {c f g : ℕ → ℝ} (hc : ∀ i ≤ D, 0 < c i)
    (hf : ∀ i ≤ D, natRow D x c f i ≤ natRow D x c g i) :
    ∀ i ≤ D, f i ≤ g i := by
  let δ (i : ℕ) := g i-f i
  have H (i : ℕ) (hi : i ≤ D) : 0 ≤ natRow D x c δ i := by
    have e : natRow D x c δ i = natRow D x c g i - natRow D x c f i := by
      dsimp [natRow,δ]
      ring
    exact e ▸ sub_nonneg.mpr (hf i hi) 
  intro i hi
  by_contra ht
  obtain ⟨j,hj,hMin⟩ := Finset.exists_min_image (range (D+1)) δ
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩
  have hjD := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hj' : δ j < 0 :=
    (hMin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans_lt (sub_neg.mpr (lt_of_not_ge ht))
  have hb : 0 ≤ x*j*((j:ℝ)-1) := by
    by_cases hz : j = 0
    · simp [hz]
    · have hJ : (1:ℝ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
      positivity
  have hprev : x*j*((j:ℝ)-1)*(δ j-δ (j-1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb
    (sub_nonpos.mpr (hMin _ (Finset.mem_range.mpr (by omega))))
  have hNext : ((D:ℝ)-j)*(δ j-δ (j+1)) ≤ 0 := by
    by_cases hjz : j = D
    · simp [hjz]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hjD))
        (sub_nonpos.mpr (hMin _ (Finset.mem_range.mpr (by omega))))
  exact (not_lt_of_ge (H j hjD)) (by
    unfold natRow
    linarith [mul_neg_of_pos_of_neg (hc j hjD) hj'])

private theorem scale_pos {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ) (i : ℕ) :
    0 < testScale x τ i := by unfold testScale; positivity

private theorem scale_mono {x τ : ℝ} (hx : 0 ≤ x) : Monotone (testScale x τ) := by
  intro i j hij
  unfold testScale
  gcongr

private theorem scale_step {x τ : ℝ} (i : ℕ) :
    testScale x τ (i+1) = testScale x τ i+x := by
  simp only [testScale,Nat.cast_succ]
  ring

private theorem scale_xd_le {D : ℕ} {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ)
    (hscale : x*((D:ℝ)+1) ≤ (1+x*τ)^2) (i : ℕ) :
    x*((D:ℝ)+1) ≤ (testScale x τ i)^2 :=
  hscale.trans (by
    have hm := scale_mono (τ := τ) hx (Nat.zero_le i)
    have h0 := scale_pos hx hτ 0
    simp only [testScale,Nat.cast_zero,add_zero] at hm h0
    exact pow_le_pow_left₀ h0.le hm 2)

private theorem inv_step_le {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ) (i : ℕ) :
    (testScale x τ i)⁻¹-(testScale x τ (i+1))⁻¹ ≤ x/(testScale x τ i)^2 := by
  let b := testScale x τ i
  let b' := testScale x τ (i+1)
  have hb : 0 < b := scale_pos hx hτ i
  have hb' : 0 < b' := scale_pos hx hτ (i+1)
  have he : b' = b+x := scale_step i
  have hsub : b⁻¹-b'⁻¹ = x/(b*b') := by field_simp [hb.ne',hb'.ne']; linarith
  change b⁻¹-b'⁻¹ ≤ _
  rw [hsub]
  apply div_le_div_of_nonneg_left hx (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (scale_mono hx (show i ≤ i+1 by omega)) hb.le

private theorem row_test_barrier {D : ℕ} {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ)
    (hscale : x*((D:ℝ)+1) ≤ (1+x*τ)^2) (i : ℕ) (hi : i ≤ D) :
    occupancyTestOp D x (fun j => (testScale x τ j)⁻¹) i ≤ 3 := by
  let b := testScale x τ i
  have hb : 0 < b := scale_pos hx hτ i
  have hk : (1+2*x*i)*b⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hb]
    have hn := mul_nonneg hx hτ
    dsimp [b,testScale]
    linarith
  have hDB : 0 ≤ (D:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hi)
  have hsc := scale_xd_le hx hτ hscale i
  have hfrac : ((D:ℝ)-i)*(x/b^2) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < b^2)]
    have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    have H := mul_le_mul_of_nonneg_right (by linarith : (D:ℝ)-i ≤ D+1) hx
    linarith only [H,hsc]
  have hforward := (mul_le_mul_of_nonneg_left (inv_step_le hx hτ i) hDB).trans hfrac
  have hback : x*i*((i:ℝ)-1)*((testScale x τ i)⁻¹ - (testScale x τ (i-1))⁻¹) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · by_cases hi0 : i = 0
      · simp [hi0]
      · have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi0)
        positivity
    · apply sub_nonpos.mpr
      exact inv_anti₀ (scale_pos hx hτ _) (scale_mono hx (Nat.sub_le _ _))
  unfold occupancyTestOp
  change (1+2*x*i)*b⁻¹ + _ + _ ≤ 3
  linarith only [hk,hforward,hback]

theorem test_height_mesoscopic {D : ℕ} {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ)
    (hscale : x*((D:ℝ)+1) ≤ (1+x*τ)^2)
    {h : ℕ → ℝ} (he : ∀ i ≤ D, occupancyTestOp D x h i = 1) :
    ∀ i ≤ D, (3*testScale x τ i)⁻¹ ≤ h i := by
  let c (i : ℕ) : ℝ := 1 + 2*x*i
  apply natRow_compare (D := D) hx (c := c) (by intro i hi; dsimp [c]; positivity)
  intro i hi
  have H := row_test_barrier hx hτ hscale i hi
  have e : natRow D x c (fun j => (3*testScale x τ j)⁻¹) i =
      occupancyTestOp D x (fun j => (testScale x τ j)⁻¹) i / 3 := by
    simp only [natRow,c,occupancyTestOp,mul_inv,show (3:ℝ)⁻¹ = 1/3 by norm_num]
    ring
  change natRow D x c (fun j => (3*testScale x τ j)⁻¹) i ≤ occupancyTestOp D x h i
  rw [e,he _ hi]
  linarith

private theorem inv_sq_step_le {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ) (i : ℕ) :
    (testScale x τ i)⁻¹^2-(testScale x τ (i+1))⁻¹^2 ≤ 2*x/(testScale x τ i)^3 := by
  let b := testScale x τ i
  let b' := testScale x τ (i+1)
  have hb : 0 < b := scale_pos hx hτ i
  have hb' : 0 < b' := scale_pos hx hτ (i+1)
  have hInv : b'⁻¹ ≤ b⁻¹ := inv_anti₀ hb (scale_mono hx (show i ≤ i+1 by omega))
  change b⁻¹^2-b'⁻¹^2 ≤ 2*x/b^3
  calc
    _ = (b⁻¹-b'⁻¹)*(b⁻¹+b'⁻¹) := by ring
    _ ≤ (x/b^2)*(2/b) := mul_le_mul (inv_step_le hx hτ i) (by
      rw [div_eq_mul_inv]
      linarith only [hInv]) (by positivity) (by positivity)
    _ = _ := by field_simp [hb.ne']

private theorem row_slope_barrier {D : ℕ} {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ)
    (hscale : x*((D:ℝ)+1) ≤ (1+x*τ)^2) (i : ℕ) (hi : i < D) :
    occupancySlopeOp D x (fun j => x*(testScale x τ j)⁻¹^2) i ≤ 6*x/testScale x τ i := by
  let b := testScale x τ i
  have hb : 0 < b := scale_pos hx hτ i
  have hk : (2+4*x*i)*(x*b⁻¹^2) ≤ 4*x/b := by
    calc
      _ = ((2+4*x*i)/b)*(x/b) := by field_simp [hb.ne']
      _ ≤ 4*(x/b) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ hb]
        have hn := mul_nonneg hx hτ
        dsimp [b,testScale]
        linarith
      _ = _ := by ring
  have hDB : 0 ≤ (D:ℝ)-i-1 := by
    have He : (i:ℝ) + 1 ≤ D := by exact_mod_cast Nat.succ_le_of_lt hi
    linarith
  have hsc := scale_xd_le hx hτ hscale i
  have hfrac : ((D:ℝ)-i-1)*(x*(2*x/b^3)) ≤ 2*x/b := by
    calc
      _ = (2*x/b)*((((D:ℝ)-i-1)*x)/b^2) := by field_simp [hb.ne']
      _ ≤ (2*x/b)*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by positivity : 0 < b^2)]
        have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
        have H := mul_le_mul_of_nonneg_right (by linarith : (D:ℝ)-i-1 ≤ D+1) hx
        linarith only [H,hsc]
      _ = _ := mul_one _
  have hforward : ((D:ℝ)-i-1)*(x*b⁻¹^2-x*(testScale x τ (i+1))⁻¹^2) ≤ 2*x/b := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_sq_step_le hx hτ i) hx) hDB).trans hfrac
  have hback : x*i*((i:ℝ)-1)*(x*b⁻¹^2-x*(testScale x τ (i-1))⁻¹^2) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · by_cases hi0 : i = 0
      · simp [hi0]
      · have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi0)
        positivity
    · apply sub_nonpos.mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (scale_pos hx hτ _)
          (scale_mono hx (Nat.sub_le _ _))) 2) hx
  unfold occupancySlopeOp
  change (2+4*x*i)*(x*b⁻¹^2) +
    ((D:ℝ)-i-1)*(x*b⁻¹^2-x*(testScale x τ (i+1))⁻¹^2) +
    x*i*((i:ℝ)-1)*(x*b⁻¹^2-x*(testScale x τ (i-1))⁻¹^2) ≤ 6*x/b
  calc
    _ ≤ 4*x/b + 2*x/b + 0 := add_le_add (add_le_add hk hforward) hback
    _ = _ := by ring

private theorem slope_equation {D : ℕ} {x : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i ≤ D, occupancyTestOp D x h i = 1) {i : ℕ} (hi : i < D) :
    occupancySlopeOp D x (fun j => h j - h (j+1)) i = 2*x*h (i+1) := by
  have he : occupancyTestOp D x h i - occupancyTestOp D x h (i+1) =
      occupancySlopeOp D x (fun j => h j - h (j+1)) i - 2*x*h (i+1) := by
    cases i with
    | zero => simp [occupancyTestOp,occupancySlopeOp]; ring
    | succ i =>
      simp only [occupancyTestOp,occupancySlopeOp,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      ring
  rw [hs _ hi.le,hs _ (Nat.succ_le_of_lt hi),sub_self] at he
  linarith

theorem test_slope_mesoscopic {D : ℕ} {x τ : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hτ : 0 ≤ τ) (hscale : x*((D:ℝ)+1) ≤ (1+x*τ)^2)
    {h : ℕ → ℝ} (he : ∀ i ≤ D, occupancyTestOp D x h i = 1) :
    ∀ i < D, x/(18*(testScale x τ i)^2) ≤ h i-h (i+1) := by
  cases D with
  | zero => intro i hi; omega
  | succ D =>
    let c (i : ℕ) : ℝ := 2+4*x*i
    let f (i : ℕ) : ℝ := x/(18*(testScale x τ i)^2)
    let g (i : ℕ) : ℝ := h i-h (i+1)
    intro i hi
    apply natRow_compare (D := D) hx (c := c) (f := f) (g := g)
      (by intro j hj; dsimp [c]; positivity) ?_ i (by omega)
    intro j hj
    have E (a : ℕ) : f a = (x*(testScale x τ a)⁻¹^2)/18 := by
      have H := (scale_pos hx hτ a).ne'
      dsimp [f]
      field_simp [H]
    have EJ : natRow D x c f j =
        occupancySlopeOp (D+1) x (fun a => x*(testScale x τ a)⁻¹^2) j / 18 := by
      simp only [natRow,E,c,occupancySlopeOp,Nat.cast_succ]
      ring
    have EG : natRow D x c g j = occupancySlopeOp (D+1) x g j := by
      simp only [natRow,c,occupancySlopeOp,Nat.cast_succ]
      ring
    rw [EJ,EG,slope_equation he (by omega)]
    have hH := test_height_mesoscopic hx hτ hscale he (j+1) (by omega)
    let b := testScale x τ j
    let b' := testScale x τ (j+1)
    have hb : 0 < b := scale_pos hx hτ _
    have hb' : 0 < b' := scale_pos hx hτ _
    have hlarge : 1 ≤ b := by
      dsimp [b,testScale]
      have hnon : 0 ≤ x*(τ+(j:ℝ)) := by positivity
      linarith
    have hstep : b' ≤ 2*b := by linarith [show b' = b+x from scale_step j]
    calc
      _ ≤ (6*x/b)/18 := div_le_div_of_nonneg_right
        (row_slope_barrier hx hτ hscale j (by omega)) (by norm_num)
      _ = 2*x/(3*(2*b)) := by ring
      _ ≤ 2*x/(3*b') := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        gcongr
      _ = 2*x*(3*b')⁻¹ := div_eq_mul_inv _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)

private theorem testOp_from_boundary {D : ℕ} {x : ℝ} {h : ℕ → ℝ}
    (he : ∀ r ≤ D+1, leftTest (D+1) h r - x*rightTest h r = ((D+1:ℕ):ℝ)*h 0-r) :
    ∀ i ≤ D, occupancyTestOp D x h i = 1 := by
  intro i hi
  have HH := he i (by omega)
  have HN := he (i+1) (by omega)
  have H : occupancyTestOp D x h i =
      (leftTest (D+1) h i - x*rightTest h i) - (leftTest (D+1) h (i+1) - x*rightTest h (i+1)) := by
    cases i with
    | zero => simp [leftTest,rightTest,occupancyTestOp]; ring
    | succ i =>
      simp only [leftTest,rightTest,occupancyTestOp,Nat.add_sub_cancel,Nat.cast_succ]
      ring
  rw [H,HH,HN]
  push_cast
  ring

/-- Existence of the exact deletion test with both barriers from ABSOLUTE §1. -/
theorem exists_mesoscopicTest (D : ℕ) {x τ : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (hτ : 0 ≤ τ)
    (hscale : x*((D:ℝ)+1) ≤ (1+x*τ)^2) :
    ∃ h : ℕ → ℝ, Antitone h ∧ (∀ i ≤ D, (3*testScale x τ i)⁻¹ ≤ h i) ∧
      (∀ i < D, x/(18*(testScale x τ i)^2) ≤ h i-h (i+1)) ∧
      ∀ r ≤ D+1, leftTest (D+1) h r - x*rightTest h r = ((D+1:ℕ):ℝ)*h 0-r := by
  obtain ⟨h,hh,_,_,he⟩ := exists_occupancyTest D hx
  have hB (r : ℕ) (hr : r ≤ D+1) : leftTest (D+1) h r - x*rightTest h r =
      ((D+1:ℕ):ℝ)*h 0-r := by
    unfold leftTest rightTest
    convert he r hr using 1
    ring
  exact ⟨h,hh,test_height_mesoscopic hx.le hτ hscale (testOp_from_boundary hB),
    test_slope_mesoscopic hx.le hx₁ hτ hscale (testOp_from_boundary hB),hB⟩

#print axioms exists_mesoscopicTest

end KiwiLean.R552

import KiwiLean.R007.WindowEnergy

/-! # Tests on disjoint windows of independent signs -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

abbrev Bits (d : ℕ) := Fin d → Bool
def Reads {d : ℕ} (D : ℕ) (E : Bits d → Prop) :=
  ∀ b c, (∀ i : Fin d, i.val < D → b i = c i) → (E b ↔ E c)

private theorem separate {d D : ℕ} {E : Bits d → Prop} (he : Reads D E)
    {F : Bits d → Prop} (hf : ∀ b c, (∀ i : Fin d, D ≤ i.val → b i = c i) → (F b ↔ F c)) :
    (2:ℝ)^d * (∑ b, yes (E b ∧ F b)) = (∑ b, yes (E b)) * ∑ b, yes (F b) := by
  let f (z : Bits d × Bits d) : Bits d × Bits d :=
    (fun i => if i.val < D then z.1 i else z.2 i,fun i => if i.val < D then z.2 i else z.1 i)
  have hi : Function.Involutive f := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : i.val < D <;> simp [f,h]
  let e : (Bits d × Bits d) ≃ (Bits d × Bits d) := ⟨f,f,hi,hi⟩
  have H := e.sum_comp (fun z => yes (E z.1 ∧ F z.1))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at H
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    show (Fintype.card (Bits d):ℝ) = 2^d by simp [Bits]] at H
  rw [← H,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [he _ b (by intro i h; exact ite_eq_left h),hf _ c (by intro i h; exact ite_eq_right (not_lt.mpr h))]
  by_cases h : E b <;> simp [yes,h]

abbrev Test (n : ℕ) := atArea n → Bits n.sqrt → Prop
def testCount {n : ℕ} (E : Test n) := ∑ u, ∑ b, yes (E u b)
def totalCount (n : ℕ) := partCount n * 2^n.sqrt
def passes {n : ℕ} (w : ℕ → ℝ) (L : ℝ) (u : atArea n) (b : Bits n.sqrt) :=
  -L ≤ bitSum (steps u w) b

theorem reads_passes {n D k R : ℕ} {L : ℝ} (u : atArea n) :
    Reads R (passes (windowW D k R) L u) := by
  intro b c h
  unfold passes bitSum
  suffices (∑ i, if b i then steps u (windowW D k R) i else -steps u (windowW D k R) i) =
      (∑ i, if c i then steps u (windowW D k R) i else -steps u (windowW D k R) i) by rw [this]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < R
  · rw [h i hi]
  simp [steps,windowW,hi]

theorem test_contraction {n D k R : ℕ} {L : ℝ} (hl : 0 < L)
    {E : Test n} (he : ∀ u, Reads D (E u)) :
    testCount (fun u b => E u b ∧ passes (windowW D k R) L u b) ≤
      23/24 * testCount E + (∑ u : atArea n, yes (underpowered (windowW D k R) L u)) * 2^n.sqrt := by
  let w := windowW D k R
  unfold testCount
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  let F := passes w L u
  have hf : ∀ b c, (∀ i : Fin n.sqrt, D ≤ i.val → b i = c i) → (F b ↔ F c) := by
    intro b c h
    unfold F passes bitSum
    suffices (∑ i, if b i then steps u w i else -steps u w i) =
        (∑ i, if c i then steps u w i else -steps u w i) by rw [this]
    apply sum_congr rfl
    intro i _
    by_cases hi : D ≤ i.val
    · rw [h i hi]
    simp [steps,w,windowW,hi]
  by_cases hu : underpowered w L u
  · rw [yes_true hu,one_mul]
    refine le_trans (b := ∑ _ : Bits n.sqrt, (1:ℝ)) (sum_le_sum fun _ _ => yes_le_one _) ?_
    have hp := sum_nonneg (s:=univ) (fun b _ => yes_nonneg (E u b))
    simpa [Bits] using (le_add_of_nonneg_left (mul_nonneg (show (0:ℝ) ≤ 23/24 by norm_num) hp)
      (a := (2:ℝ)^n.sqrt))
  rw [yes_false hu,zero_mul,add_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n.sqrt by positivity)
  rw [separate (he u) hf]
  have hb := bit_pass (steps u w) hl (le_of_not_gt hu)
  exact (mul_le_mul_of_nonneg_left hb (sum_nonneg (fun b _ => yes_nonneg (E u b)))).trans_eq
    (by ring)

def survives {n : ℕ} (u : atArea n) (b : Bits n.sqrt) :=
  gapTests (fun _ => 0) (scramble b u).val

theorem survives_nonneg {n : ℕ} {u : atArea n} {b : Bits n.sqrt} (h : survives u b) (k : ℕ) :
    0 ≤ bitSum (steps u (cutW k)) b := by
  let v := (scramble b u).val
  have ha (x : Fin v.d → ℕ) : cappedMass (min k v.d) x = cappedMass k x := by
    unfold cappedMass
    apply sum_congr rfl
    intro i _
    rw [min_assoc,min_eq_right (show i.val+1 ≤ v.d from i.isLt)]
  have he : cappedMass k v.counts.1 ≤ cappedMass k v.counts.2 := by
    simpa only [ha,Nat.add_zero] using h (min k v.d) (min_le_right ..)
  have hw := weighted_cuts u b k
  dsimp only at hw
  have hx : 0 ≤ (cappedMass k v.counts.2:ℝ) - cappedMass k v.counts.1 :=
    sub_nonneg.mpr (Nat.cast_le.mpr he)
  rw [hw] at hx
  simpa only [bitSum,steps,cutW,signStep,apply_ite Int.cast,Int.cast_neg,mul_ite,mul_neg] using hx

theorem missed_sq {n D k R : ℕ} {L : ℝ} (hl : 0 < L) :
    L^2 * testCount (n:=n) (fun u b => survives u b ∧ ¬passes (windowW D k R) L u b) ≤
      (2:ℝ)^n.sqrt * ∑ u : atArea n, ∑ i, steps u (fun i => cutW k i - windowW D k R i) i ^ 2 := by
  let w := windowW D k R
  let t (i : ℕ) := cutW k i - w i
  unfold testCount
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro u _
  rw [← (bit_moments (steps u t)).1,mul_sum]
  apply sum_le_sum
  intro b _
  by_cases h : survives u b ∧ ¬passes w L u b
  · rw [yes_true h,mul_one]
    have he : bitSum (steps u t) b = bitSum (steps u (cutW k)) b - bitSum (steps u w) b := by
      unfold bitSum
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      cases hi : b i <;> simp [steps,t,sub_mul]
      ring
    have hn := survives_nonneg h.1 k
    have hm : bitSum (steps u w) b < -L := lt_of_not_ge h.2
    exact pow_le_pow_left₀ hl.le (by linarith) _
  rw [yes_false h,mul_zero]
  exact sq_nonneg _

#print axioms test_contraction
#print axioms missed_sq
end KiwiLean.R007.Switch

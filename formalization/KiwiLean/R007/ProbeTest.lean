import KiwiLean.R007.WindowEnergy

/-! # Tests on disjoint windows of independent signs -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

abbrev Bits (d : ℕ) := Fin d → Bool
namespace Probe
variable {Ω : Type} [Fintype Ω] {d : ℕ} (I : Fin d → ℕ) (X : Ω → Fin d → ℝ)
def Reads (D : ℕ) (E : Bits d → Prop) :=
  ∀ b c, (∀ i : Fin d, I i < D → b i = c i) → (E b ↔ E c)

private theorem separate {D : ℕ} {E : Bits d → Prop} (he : Reads I D E)
    {F : Bits d → Prop} (hf : ∀ b c, (∀ i : Fin d, D ≤ I i → b i = c i) → (F b ↔ F c)) :
    (2:ℝ)^d * (∑ b, yes (E b ∧ F b)) = (∑ b, yes (E b)) * ∑ b, yes (F b) := by
  let f (z : Bits d × Bits d) : Bits d × Bits d :=
    (fun i => if I i < D then z.1 i else z.2 i,fun i => if I i < D then z.2 i else z.1 i)
  have hi : Function.Involutive f := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : I i < D <;> simp [f,h]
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

abbrev Test (Ω : Type) (d : ℕ) := Ω → Bits d → Prop
def testCount (E : Test Ω d) := ∑ u, ∑ b, yes (E u b)
def totalCount (N : ℝ) (d : ℕ) := N * 2^d
def steps (u : Ω) (w : ℕ → ℝ) (i : Fin d) : ℝ := w (I i) * X u i
def underpowered (w : ℕ → ℝ) (L : ℝ) (u : Ω) := (∑ i, steps I X u w i ^ 2) < 2*L^2
def passes (w : ℕ → ℝ) (L : ℝ) (u : Ω) (b : Bits d) :=
  -L ≤ bitSum (steps I X u w) b

omit [Fintype Ω] in
theorem reads_passes {D k R : ℕ} {L : ℝ} (u : Ω) :
    Reads I R (passes I X (windowW D k R) L u) := by
  intro b c h
  unfold passes bitSum
  suffices (∑ i, if b i then steps I X u (windowW D k R) i else -steps I X u (windowW D k R) i) =
      (∑ i, if c i then steps I X u (windowW D k R) i else -steps I X u (windowW D k R) i) by rw [this]
  apply sum_congr rfl
  intro i _
  by_cases hi : I i < R
  · rw [h i hi]
  simp [steps,windowW,hi]

theorem test_contraction {D k R : ℕ} {L : ℝ} (hl : 0 < L)
    {E : Test Ω d} (he : ∀ u, Reads I D (E u)) :
    testCount (fun u b => E u b ∧ passes I X (windowW D k R) L u b) ≤
      23/24 * testCount E + (∑ u : Ω, yes (underpowered I X (windowW D k R) L u)) * 2^d := by
  let w := windowW D k R
  unfold testCount
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  let F := passes I X w L u
  have hf : ∀ b c, (∀ i : Fin d, D ≤ I i → b i = c i) → (F b ↔ F c) := by
    intro b c h
    unfold F passes bitSum
    suffices (∑ i, if b i then steps I X u w i else -steps I X u w i) =
        (∑ i, if c i then steps I X u w i else -steps I X u w i) by rw [this]
    apply sum_congr rfl
    intro i _
    by_cases hi : D ≤ I i
    · rw [h i hi]
    simp [steps,w,windowW,hi]
  by_cases hu : underpowered I X w L u
  · rw [yes_true hu,one_mul]
    refine le_trans (b := ∑ _ : Bits d, (1:ℝ)) (sum_le_sum fun _ _ => yes_le_one _) ?_
    have hp := sum_nonneg (s:=univ) (fun b _ => yes_nonneg (E u b))
    simpa [Bits] using (le_add_of_nonneg_left (mul_nonneg (show (0:ℝ) ≤ 23/24 by norm_num) hp)
      (a := (2:ℝ)^d))
  rw [yes_false hu,zero_mul,add_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^d by positivity)
  rw [separate I (he u) hf]
  have hb := bit_pass (steps I X u w) hl (le_of_not_gt hu)
  exact (mul_le_mul_of_nonneg_left hb (sum_nonneg (fun b _ => yes_nonneg (E u b)))).trans_eq
    (by ring)

theorem missed_sq {D k R : ℕ} {L : ℝ} (hl : 0 < L)
    {survives : Test Ω d}
    (hs : ∀ u b, survives u b → 0 ≤ bitSum (steps I X u (cutW k)) b) :
    L^2 * testCount (fun u b => survives u b ∧ ¬passes I X (windowW D k R) L u b) ≤
      (2:ℝ)^d * ∑ u : Ω, ∑ i, steps I X u (fun i => cutW k i - windowW D k R i) i ^ 2 := by
  let w := windowW D k R
  let t (i : ℕ) := cutW k i - w i
  unfold testCount
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro u _
  rw [← (bit_moments (steps I X u t)).1,mul_sum]
  apply sum_le_sum
  intro b _
  by_cases h : survives u b ∧ ¬passes I X w L u b
  · rw [yes_true h,mul_one]
    have he : bitSum (steps I X u t) b = bitSum (steps I X u (cutW k)) b - bitSum (steps I X u w) b := by
      unfold bitSum
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      cases hi : b i <;> simp [steps,t,sub_mul]
      ring
    have hn := hs u b h.1
    have hm : bitSum (steps I X u w) b < -L := lt_of_not_ge h.2
    exact pow_le_pow_left₀ hl.le (by linarith) _
  rw [yes_false h,mul_zero]
  exact sq_nonneg _

#print axioms test_contraction
#print axioms missed_sq
end Probe
end KiwiLean.R007.Switch

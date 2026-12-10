module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Choice of the odd index in the uniform Andrews–El Bachraoui argument. -/

@[expose] public section
namespace KiwiLean.Audit1_1

/-- Choose the last cosine peak below `m-1` in the squared coordinate, then
round to the nearest odd integer. -/
theorem exists_odd_phase (m : ℕ) (hm : 10000 ≤ m) :
    ∃ r : ℕ, Odd r ∧ r ≤ m ∧ (95/100 : ℝ)*(m:ℝ) < (r:ℝ) ∧
      (99/100 : ℝ) ≤ Real.cos (Real.pi*Real.sqrt ((r:ℝ)+1/4) - 11*Real.pi/4) := by
  have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 ≤ (m : ℝ) := by linarith only [hmR]
  let A := Real.sqrt ((m : ℝ)-3/4)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A^2 = (m : ℝ)-3/4 := Real.sq_sqrt (by linarith only [hmR])
  have hA99 : (99 : ℝ) < A := by
    by_contra h
    have hle := le_of_not_gt h
    have hprod := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (99:ℝ)+A by linarith)
    nlinarith only [hprod,hAsq,hmR]
  have hAupper : A ≤ (m:ℝ)/100 := by
    have hprod := mul_nonneg hm0 (sub_nonneg.mpr hmR)
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hprod]⟩
  let z : ℕ := ⌊(A-11/4)/2⌋₊
  let B : ℝ := 2*(z:ℝ)+11/4
  have hzLe : (z : ℝ) ≤ (A-11/4)/2 := Nat.floor_le (by linarith only [hA99])
  have hzLt : (A-11/4)/2 < (z : ℝ)+1 := Nat.lt_floor_add_one _
  have hBA : B ≤ A := by dsimp only [B]; linarith only [hzLe]
  have hAB : A-2 < B := by dsimp only [B]; linarith only [hzLt]
  have hB97 : (97:ℝ) < B := by linarith only [hA99,hAB]
  let b : ℝ := B^2-1/4
  have hb0 : 0 ≤ b := by
    dsimp only [b]
    have hprod := mul_nonneg (show 0 ≤ B-1 by linarith only [hB97])
      (show 0 ≤ B+1 by linarith only [hB97])
    nlinarith only [hprod]
  have hGap : (A-B)*(A+B) < 4*A := calc
    _ < 2*(A+B) := mul_lt_mul_of_pos_right
      (by linarith only [hAB]) (by linarith only [hA0,hB97])
    _ ≤ _ := by linarith only [hBA]
  have hbLower : (m : ℝ)-1-4*A < b := by
    dsimp only [b]
    nlinarith only [hGap,hAsq]
  have hbUpper : b ≤ (m : ℝ)-1 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hBA) (show 0 ≤ A+B by linarith only [hA0,hB97])
    dsimp only [b]
    nlinarith only [hprod,hAsq]
  let u : ℕ := ⌊b/2⌋₊
  let r : ℕ := 2*u+1
  have huLe : (u:ℝ) ≤ b/2 := Nat.floor_le (by linarith only [hb0])
  have huLt : b/2 < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have hrEq : (r:ℝ) = 2*(u:ℝ)+1 := by simp [r]
  have hrLower : b-1 < (r:ℝ) := by linarith only [huLt,hrEq]
  have hrUpper : (r:ℝ) ≤ b+1 := by linarith only [huLe,hrEq]
  have hrM : r ≤ m := by
    exact_mod_cast (show (r:ℝ) ≤ (m:ℝ) by linarith only [hrUpper,hbUpper])
  have hrLarge : (95/100 : ℝ)*(m:ℝ) < (r:ℝ) :=
    by linarith only [hmR,hbLower,hrLower,hAupper]
  have hround : |(r:ℝ)-b| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hrLower], by linarith only [hrUpper]⟩
  let R := Real.sqrt ((r:ℝ)+1/4)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R^2 = (r:ℝ)+1/4 := Real.sq_sqrt (by positivity)
  have hR97 : (97:ℝ) < R := by
    by_contra h
    have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (show 0 ≤ (97:ℝ)+R by linarith only [hR0])
    nlinarith only [hprod,hRsq,hrLarge,hmR]
  have hscaled : 194*|R-B| ≤ 1 := calc
    _ ≤ (R+B)*|R-B| := mul_le_mul_of_nonneg_right (by linarith only [hR97,hB97]) (abs_nonneg _)
    _ = |(R+B)*(R-B)| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hR0,hB97] : 0 ≤ R+B)]
    _ = |(r:ℝ)-b| := by
      congr 1
      dsimp only [b]
      nlinarith only [hRsq]
    _ ≤ _ := hround
  let θ := Real.pi*(R-B)
  have hphase : Real.pi*R - 11*Real.pi/4 = θ+(z:ℝ)*(2*Real.pi) := by
    dsimp only [θ,B]
    ring
  have habs : |θ| ≤ 1/50 := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hPi := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (abs_nonneg (R-B))
    linarith only [hscaled,hPi]
  have hθsq : θ^2 ≤ (1/50:ℝ)^2 := by
    have hh := abs_le.mp habs
    have hprod := mul_nonneg (sub_nonneg.mpr hh.2)
      (show 0 ≤ (1/50:ℝ)+θ by linarith only [hh.1])
    nlinarith only [hprod]
  refine ⟨r, ⟨u,rfl⟩, hrM,hrLarge, ?_⟩
  change (99/100 : ℝ) ≤ Real.cos (Real.pi*R-11*Real.pi/4)
  rw [hphase, Real.cos_add_nat_mul_two_pi]
  exact (show (99/100:ℝ) ≤ 1-θ^2/2 by linarith only [hθsq]).trans
    Real.one_sub_sq_div_two_le_cos

#print axioms exists_odd_phase

end KiwiLean.Audit1_1

module

public import KiwiLean.P16a.TiltedMeanBasic

/-! A uniform lower bound for the weight of the tail after removing the
two largest prime factors of a label. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Finset Real

/-- The gap between the first two log sizes and the unused budget are
both controlled by the slack in the profile estimate. -/
private theorem slack {X Y L μ M r : ℝ} (hr : 3 ≤ r) (hμ : r*μ = L)
    (hxy : Y ≤ X) (hM : M ≤ (r-2)*Y) (hL : X+Y+M ≤ L) :
    let D := L-(X+Y+M)+(X+Y)/2-μ
    0 ≤ D ∧ |X-μ| ≤ 4*D ∧ |Y-μ| ≤ 4*D ∧ Y ≤ μ+D := by
  intro D
  have hg : 4*(L-(X+Y+M)) + (X-Y) ≤ 6*D := by
    apply (mul_le_mul_iff_right₀ (show 0 < r by linarith)).mp
    unfold D
    linarith only [hμ,hM,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hxy),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hL)]
  unfold D at *
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;> linarith only [hg,hL,hxy]

/-- Every log size in the tail is at most μ + D. Summing its distance
from μ therefore costs at most twice the slack per factor. -/
private theorem tail_cost {T : Finset ℕ} {r X Y L μ : ℝ} (hr : 3 ≤ r)
    (hc : (T.card : ℝ) = r-2) (hμ : r*μ = L)
    (hT : ∀ p ∈ T, log p ≤ Y) (hL : X+Y+(∑ p ∈ T, log p) ≤ L)
    {D : ℝ} (hD : D = L-(X+Y+∑ p ∈ T, log p)+(X+Y)/2-μ)
    (h₀ : 0 ≤ D) (hy : Y ≤ μ+D) :
    (∑ p ∈ T, |log p-μ|/(16*r)) ≤ D/8 := by
  have hm := sum_le_sum (s := T) (f := fun p : ℕ => |log p-μ|)
    (g := fun p : ℕ => μ+2*D-log p) (fun p hp => abs_le.mpr
      ⟨by linarith only [h₀],by linarith only [hT p hp,hy]⟩)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at hm
  have hpos : 0 < r := by linarith
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [hm,hμ,hD,hL,h₀]

/-- Common weight lower bound using only the cardinality and the rounded
logs of the two largest primes. The exponential gain in W allows summation
over the possible endpoint profiles. -/
theorem profile {L d : ℝ} {r x y : ℕ} {T : Finset ℕ} (hr : 3 ≤ r)
    (hc : T.card + 2 = r) (hT : ∀ p ∈ T, p.Prime ∧ p ≤ y)
    (hy : d+10000 ≤ log y) (hd : 0 < d) (hx : log y ≤ log x)
    (hL : log x + log y + ∑ p ∈ T, log p ≤ L) :
    let μ := L/r
    let A := (⌈log x⌉₊ : ℝ)
    let B := (⌈log y⌉₊ : ℝ)
    let W := |A-μ|+|B-μ|
    exp (-(L - μ - (A+B)/2 - W/100 - ((r:ℝ)-2)*(d+10000-penalty L d r) + 10)) ≤
      ∏ p ∈ T, weight L d r p := by
  intro μ A B W
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hc' : (T.card : ℝ) = (r:ℝ)-2 :=
    eq_sub_of_add_eq (by exact_mod_cast hc)
  have hμ : (r:ℝ)*μ = L := mul_div_cancel₀ _ (by linarith only [hr'])
  have ht (p : ℕ) (hp : p ∈ T) : log p ≤ log y :=
    log_le_log (by exact_mod_cast (hT p hp).1.pos) (Nat.cast_le.mpr (hT p hp).2)
  have hM := sum_le_card_nsmul T (fun p => log p) (log y) ht
  rw [nsmul_eq_mul,hc'] at hM
  let D := L-(log x+log y+∑ p ∈ T, log p)+(log x+log y)/2-μ
  obtain ⟨h₀,h₁,h₂,h₃⟩ := slack hr' hμ hx hM hL
  have hcost := tail_cost hr' hc' hμ ht hL (D := D) rfl h₀ h₃
  have ha : A ≤ log x+1 := (Nat.ceil_lt_add_one (by linarith only [hy,hd,hx])).le
  have hb : B ≤ log y+1 := (Nat.ceil_lt_add_one (by linarith only [hy,hd])).le
  have hW : W ≤ 8*D + 2 := by
    change |log x-μ| ≤ 4*D at h₁
    change |log y-μ| ≤ 4*D at h₂
    have hxa : log x ≤ A := Nat.le_ceil _
    have hyb : log y ≤ B := Nat.le_ceil _
    have ha' : |A-μ| ≤ 4*D+1 := by
      obtain ⟨hl,hu⟩ := abs_le.mp h₁
      exact abs_le.mpr ⟨by linarith only [hl,hxa],by linarith only [hu,ha]⟩
    have hb' : |B-μ| ≤ 4*D+1 := by
      obtain ⟨hl,hu⟩ := abs_le.mp h₂
      exact abs_le.mpr ⟨by linarith only [hl,hyb],by linarith only [hu,hb]⟩
    unfold W
    linarith only [ha',hb']
  have hprod : (∏ p ∈ T, weight L d r p) =
      exp (∑ p ∈ T, (d+10000-penalty L d r - |log p-μ|/(16*r) - log p)) := by
    rw [exp_sum]
    refine prod_congr rfl fun p hp => ?_
    rw [exp_sub,exp_log (by exact_mod_cast (hT p hp).1.pos)]
    rfl
  rw [hprod,exp_le_exp,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hc']
  unfold D at hcost hW
  linarith only [hcost,h₀,hW,ha,hb]

end KiwiLean.P16a.Tilted

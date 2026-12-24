import KiwiLean.P6b.ReciprocalEnvelope
import KiwiLean.P6b.FloorLower

/-! Rounding at the moving reciprocal cap. The profile masses differ by
exactly 1/sqrt n there. This is large enough for feasibility and small
enough that the entire floor loss in the exponential tends to zero. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.FloorParts Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t n : ℕ}

def upperMass (t n : ℕ) := largeMass t (shifted t n)
def lowerMass (t n : ℕ) := smallMass t (shifted t n)
def roundedRatio (t n : ℕ) :=
  ((weight t n (upperMass t n):ℝ)/n.factorial) / leading t n

theorem shifted_interior (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, pivot t < shifted t n ∧ shifted t n < 1/(t:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (shifted_tendsto t).eventually_lt_const (pivot_upper ht)] with n hn hu
  exact ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr (pivot_lt_one ht)) (by positivity)),hu⟩

theorem shifted_masses (t : ℕ) :
    Tendsto (upperMass t) atTop (𝓝 (pivot t)) ∧
    Tendsto (lowerMass t) atTop (𝓝 (pivot t)) := by
  have ha : Continuous (largeMass t) := by unfold largeMass massGap; fun_prop
  have hb : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have h₁ := (ha.tendsto (pivot t)).comp (shifted_tendsto t)
  have h₂ := (hb.tendsto (pivot t)).comp (shifted_tendsto t)
  rw [large_pivot] at h₁
  rw [small_pivot] at h₂
  exact ⟨h₁,h₂⟩

theorem shifted_gap (ht : 1 ≤ t) (hn : 0 < n) :
    (n:ℝ) * massGap t (shifted t n) = Real.sqrt n := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm : ((t:ℝ)+1)*(1-pivot t) = (t:ℝ) := by linarith only [mul_pivot t]
  have he : (((t:ℝ)+1)*shifted t n-1)/t = (1:ℝ)/n := by
    rw [shifted,mul_add,mul_pivot,add_sub_cancel_left,← mul_div_assoc,hm]
    field_simp
  rw [massGap,he,one_div,Real.sqrt_inv,← div_eq_mul_inv,
    div_eq_iff (Real.sqrt_pos.mpr hn').ne',← sq,Real.sq_sqrt hn'.le]

theorem shifted_feasible (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, 0 < small t n (upperMass t n) ∧ small t n (upperMass t n) < big n (upperMass t n) ∧
      (collision t n (upperMass t n):ℝ) ≤ shifted t n * (n:ℝ)^2 ∧
      weight t n (upperMass t n) ≤ fPlus n (1-pivot t) ∧
      fMinus n (pivot t) * weight t n (upperMass t n) ≤ n.factorial := by
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [shifted_interior ht,eventually_gt_atTop (0:ℕ),
    hN.eventually (eventually_ge_atTop (((t:ℝ)+1)^2))] with n hq hn hlarge
  obtain ⟨hb,hba,hgap,hm,hp⟩ := mass_equations ht hq.1 hq.2
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hfit : shifted t n * (n:ℝ)^2 ≤ pivot t * (n:ℝ)^2 + (1-pivot t)*n := by
    rw [shifted,add_mul,show (1-pivot t)/(n:ℝ)*(n:ℝ)^2 = (1-pivot t)*n by field_simp]
  apply finite_threshold hn hb hba hm hp hfit
  rw [hgap,shifted_gap ht hn]
  exact Real.le_sqrt_of_sq_le hlarge

theorem floorCoeff_pivot (t : ℕ) :
    floorCoeff t (pivot t) (pivot t) (pivot t) (pivot t) = scale t := by
  rw [floorCoeff,sub_self,mul_zero,Real.exp_zero,mul_one,← pow_succ,scale]
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul_natCast (pivot_pos t).le,← Real.rpow_natCast_mul (pivot_pos t).le]
  ring_nf

theorem shifted_bulk (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : pivot t < shifted t n) (hu : shifted t n < 1/(t:ℝ)) :
    modelB t H n (shifted t n) = scale t * bulk t n (upperMass t n) (lowerMass t n) := by
  unfold modelB normalizer bulk upperMass lowerMass
  rw [tangent_right H hl.le,profile_on_branch h ht hl hu,neg_mul_neg,mul_assoc]

theorem rounded_sides (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, roundedRatio t n ≤ plusRatio t n ∧ minusRatio t n ≤ (roundedRatio t n)⁻¹ := by
  filter_upwards [eventually_gt_atTop (0:ℕ),shifted_feasible ht] with n hn hf
  obtain ⟨_,_,_,hp,hm⟩ := hf
  have hL := leading_pos t hn
  constructor
  · exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity)) hL.le
  · have h₁ : (fMinus n (pivot t) : ℝ) *
        ((weight t n (upperMass t n) : ℝ)/n.factorial) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (by positivity)]
      exact_mod_cast hm
    have hr : 0 < roundedRatio t n := by unfold roundedRatio weight; positivity
    rw [← one_div,le_div_iff₀ hr,minusRatio,roundedRatio,mul_assoc,mul_div_cancel₀ _ hL.ne']
    exact h₁

#print axioms shifted_gap
#print axioms shifted_feasible
#print axioms floorCoeff_pivot
#print axioms rounded_sides
end
end KiwiLean.P6b.Reciprocal

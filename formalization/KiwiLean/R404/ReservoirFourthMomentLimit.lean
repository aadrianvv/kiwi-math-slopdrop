import KiwiLean.R404.ReservoirMomentBudget
import KiwiLean.R404.ReservoirCost

/-! A fourth-moment budget and the two physical frequency bounds suffice
for the exact atom of the un-tilted array. This does not supply the geometric
record, the reservoir tail, or the frequency bounds for percolation. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404
variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (ν : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (ν k i)]

def reservoirArrayScale (c : ∀ k, ι k → ℝ) (L : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (∑ i, ∫ j : ℕ, (normalizedDeviation (c k i) (L k) j)^2 ∂ν k i)

theorem reservoir_scaled_mass_of_fourth_moments
    (c : ∀ k, ι k → ℝ) (n : ℕ → ℕ) (L : ℕ → ℝ)
    (anchor : ∀ k, ι k) (g : ℝ → ℝ) (hg : Integrable g)
    {a q D : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hq1 : q < 1) (hD : 0 ≤ D)
    (hL : ∀ k, 0 < L k) (hπ : ∀ k, 1 ≤ Real.pi * L k)
    (hcard : ∀ k, Fintype.card (ι k) = k+1)
    (hNear : ∀ k i u, |u| ≤ 1 →
      ‖centeredPhaseMean (ν k i) (u/L k) (c k i)‖ ≤ 1 - a*u^2)
    (hFar : ∀ k i u, i ≠ anchor k → 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (ν k i) (u/L k) (c k i)‖ ≤ q)
    (hRetain : ∀ k u, 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (ν k (anchor k)) (u/L k) (c k (anchor k))‖ ≤ ‖g u‖)
    (hmean : ∀ k, ∑ i,c k i = (n k:ℝ))
    (hCenter : ∀ k i, (∫ j : ℕ, normalizedDeviation (c k i) (L k) j ∂ν k i) = 0)
    (h4 : ∀ k i, Integrable (fun j : ℕ => normalizedDeviation (c k i) (L k) j ^ 4) (ν k i))
    (hFourth : ∀ k, (∑ i, ∫ j : ℕ, normalizedDeviation (c k i) (L k) j ^ 4 ∂ν k i) ≤
      D * (Fintype.card (ι k):ℝ)) :
    Tendsto (fun k => (reservoirArrayScale ν c L k * L k) * reservoirProductMass (ν k) (n k))
      atTop (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi))) := by
  let X (k : ℕ) (i : ι k) (j : ℕ) := normalizedDeviation (c k i) (L k) j
  let V (k : ℕ) (i : ι k) := ∫ j, X k i j ^ 2 ∂ν k i
  let M4 (k : ℕ) (i : ι k) := ∫ j, X k i j ^ 4 ∂ν k i
  let s := reservoirArrayScale ν c L
  let B := 1+D
  let C := 1+B
  let M := B/(2*a)
  have hX (k : ℕ) (i : ι k) : Measurable (X k i) := measurable_of_countable _
  have h1 (k : ℕ) (i : ι k) : Integrable (X k i) (ν k i) := by
    have H := integrable_lowerMoment_of_fourth (hX k i) (h4 k i) (p := 1) (by decide)
    exact H.mono' (hX k i).aestronglyMeasurable
      (ae_of_all _ fun j => by rw [Real.norm_eq_abs,pow_one])
  have h2 (k : ℕ) (i : ι k) : Integrable (fun j => X k i j ^ 2) (ν k i) := by
    simpa only [sq_abs] using
      integrable_lowerMoment_of_fourth (hX k i) (h4 k i) (p := 2) (by decide)
  have h3 (k : ℕ) (i : ι k) : Integrable (fun j => |X k i j|^3) (ν k i) :=
    integrable_lowerMoment_of_fourth (hX k i) (h4 k i) (p := 3) (by decide)
  have hlow (k : ℕ) (i : ι k) : 2*a ≤ V k i :=
    variance_lower_of_phase_gap _ _ _ a (h2 k i) (by simpa using hNear k i 1 (by norm_num))
  have hPos (k : ℕ) : 0 < (Fintype.card (ι k):ℝ) := by rw [hcard k]; positivity
  have hfloor (k : ℕ) : 2*a*(Fintype.card (ι k):ℝ) ≤ ∑ i, V k i := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hlow k i)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card (ι k):ℝ)] using hh
  have hVpos (k : ℕ) : 0 < ∑ i, V k i :=
    (mul_pos (by positivity : 0 < 2*a) (hPos k)).trans_le (hfloor k)
  have hs (k : ℕ) : 0 < s k := Real.sqrt_pos.2 (hVpos k)
  have he (k : ℕ) : (s k)^2 = ∑ i,V k i := Real.sq_sqrt (hVpos k).le
  have hdiv : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show 0 < 2*a by positivity)).eventually_ge_atTop (z^2)
    filter_upwards [ht] with k hk
    have h := hfloor k
    rw [← he,hcard,Nat.cast_add,Nat.cast_one] at h
    have hh : z^2 ≤ (s k)^2 := hk.trans (by linarith only [h,ha])
    exact le_of_sq_le_sq hh (hs k).le
  have hBudget (p : ℕ) (hp : p ≤ 4) (k : ℕ) (i : ι k) :
      (∫ j, |X k i j|^p ∂ν k i) ≤ 1 + M4 k i := by
    have H := integral_mono (integrable_lowerMoment_of_fourth (hX k i) (h4 k i) hp)
      ((integrable_const 1).add (h4 k i)) (fun j => abs_pow_le_one_add_fourth (X k i j) p hp)
    change _ ≤ (∫ j, 1 + X k i j ^ 4 ∂ν k i) at H
    have H4 : Integrable (fun j => X k i j ^ 4) (ν k i) := h4 k i
    rwa [integral_add (integrable_const (1:ℝ)) H4,integral_const,probReal_univ,one_smul] at H
  have hSum (p : ℕ) (hp : p ≤ 4) (k : ℕ) :
      (∑ i, ∫ j, |X k i j|^p ∂ν k i) ≤ B*(Fintype.card (ι k):ℝ) := by
    refine (sum_le_sum (fun i _ => hBudget p hp k i)).trans ?_
    rw [sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one]
    dsimp [B]
    have H := hFourth k
    change (∑ i, M4 k i) ≤ _ at H
    linarith only [H]
  have hsize (k : ℕ) : (s k)^2 ≤ B*(Fintype.card (ι k):ℝ) := by
    rw [he]
    simpa only [sq_abs] using hSum 2 (by decide) k
  have hlin (k : ℕ) : s k ≤ C*((k:ℝ)+1) := by
    have H := hsize k
    rw [hcard,Nat.cast_add,Nat.cast_one] at H
    dsimp [C]
    nlinarith only [H,sq_nonneg (s k - 1/2),Nat.cast_nonneg (α := ℝ) k]
  have hMs (k : ℕ) : B*(Fintype.card (ι k):ℝ) ≤ M*(s k)^2 := by
    dsimp [M]
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ (by positivity : 0 < 2*a)).mpr ?_
    have H := mul_le_mul_of_nonneg_left (hfloor k) (show 0 ≤ B by dsimp [B]; positivity)
    rw [← he] at H
    linarith only [H]
  refine reservoir_scaled_mass_of_centered_moments ν c n s L anchor g hg ha
    (by dsimp [B]; positivity) hq hq1 (by dsimp [M,B]; positivity)
    hs hL hπ hdiv hcard hsize hlin hNear hFar hRetain hmean h1 h2 h3 hCenter
    (fun k => (he k).symm) (fun k => (hSum 3 (by decide) k).trans (hMs k)) ?_
  intro k
  have hh : (∑ i,V k i ^ 2) ≤ ∑ i,M4 k i :=
    sum_le_sum (fun i _ => secondMoment_sq_le_fourth (h2 k i) (h4 k i))
  refine hh.trans ((hFourth k).trans (?_ : D*(Fintype.card (ι k):ℝ) ≤ M*(s k)^2))
  exact (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (hPos k).le).trans (hMs k)

#print axioms reservoir_scaled_mass_of_fourth_moments
end KiwiLean.R404

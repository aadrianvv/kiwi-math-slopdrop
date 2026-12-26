import KiwiLean.R007.LocalLogPrice
import KiwiLean.R007.CountableAssociation
import KiwiLean.R007.PinConcavity
/-! Deleting or relaxing one Gaussian block is cheap *relative to survival on all other blocks*,
uniformly in their number and rarity. Crucially, disjointness and independence are unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal

theorem gaussian_block_bridge {Ω ι κ T : Type} [MeasurableSpace Ω] [Countable ι] [Countable κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (H : IsGaussianProcess X P)
    (hm : ∀ t, Measurable (X t)) (cen : ∀ t, ∫ w,X t w ∂P=0) (pos : ∀ t u, 0 ≤ cov[X t,X u;P])
    (t : ι → T) (u : κ → T) (b : ι → ℝ) (c : κ → ℝ) (hc : ∀ j, 0 ≤ c j)
    {p δ z : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) (hz1 : z≤1)
    (one : p ≤ P.real {w | ∀ j, X (u j) w ≤ -1}) :
    let A := {w | ∀ i, X (t i) w ≤ b i}
    let B := fun d : ℝ => {w | ∀ j, X (u j) w ≤ c j+d}
    p^z * P.real (A ∩ B δ) ≤ P.real (A ∩ B (z*(-1)+(1-z)*δ)) := by
  let A := {w | ∀ i, X (t i) w ≤ b i}
  let B (d : ℝ) := {w | ∀ j, X (u j) w ≤ c j+d}
  have hw : 0 ≤ 1-z := sub_nonneg.mpr hz1
  have two : z+(1-z)=1 := by ring
  have small : p ≤ P.real (B (-1)) := one.trans (measureReal_mono (fun w h j => (h j).trans (by linarith [hc j])) (measure_ne_top P _))
  have cap : P.real (A ∩ B δ) ≤ P.real A := measureReal_mono inter_subset_left (measure_ne_top P _)
  have assoc : p*P.real (A ∩ B δ) ≤ P.real (A ∩ B (-1)) := by
    rw [mul_comm]
    exact (mul_le_mul cap small hp ENNReal.toReal_nonneg).trans
      (countable_association H hm cen pos t u b (fun j => c j+(-1)))
  let q := Sum.elim t u
  let Y : ι ⊕ κ → Ω → ℝ := X ∘ q
  let k := fun (x : ℝ) => Sum.elim b (fun j => c j+x)
  have m (x : ℝ) : {w | ∀ i, Y i w ≤ k x i} = A ∩ B x := by
    ext w
    exact ⟨fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩,
      fun h i => by cases i with | inl i => exact h.1 i | inr j => exact h.2 j⟩
  have k0 : (fun i => z*k (-1) i + (1-z)*k δ i) = k (z*(-1)+(1-z)*δ) := by
    funext j;cases j with
    | inl i =>
      change z*b i+(1-z)*b i=b i
      ring
    | inr j =>
      change z*(c j+(-1))+(1-z)*(c j+δ)=c j+(z*(-1)+(1-z)*δ)
      ring
  have pl := countable_gaussian_pl (H.comp_right q) (fun i => hm (q i)) (fun i => cen (q i)) hz hw two (k (-1)) (k δ)
  change P.real {w | ∀ i, Y i w ≤ k (-1) i} ^z * P.real {w | ∀ i, Y i w ≤ k δ i} ^(1-z) ≤
    P.real {w | ∀ i, Y i w ≤ (fun j => z*k (-1) j+(1-z)*k δ j) i} at pl
  rw [k0,m,m,m] at pl
  change p^z * P.real (A ∩ B δ) ≤ P.real (A ∩ B (z*(-1)+(1-z)*δ))
  rcases (show 0 ≤ P.real (A ∩ B δ) from ENNReal.toReal_nonneg).eq_or_lt with h|h
  · rw [← h,mul_zero];exact ENNReal.toReal_nonneg
  have bound := (mul_le_mul_of_nonneg_right (rpow_le_rpow (mul_nonneg hp h.le) assoc hz)
    (rpow_nonneg h.le (1-z))).trans pl
  rwa [mul_rpow hp h.le,mul_assoc,←rpow_add h,two,rpow_one] at bound

theorem gaussian_block_price {Ω ι κ T : Type} [MeasurableSpace Ω] [Countable ι] [Countable κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (H : IsGaussianProcess X P)
    (hm : ∀ t, Measurable (X t)) (cen : ∀ t, ∫ w,X t w ∂P=0) (pos : ∀ t u, 0 ≤ cov[X t,X u;P])
    (t : ι → T) (u : κ → T) (b : ι → ℝ) (c : κ → ℝ) (hc : ∀ j, 0 ≤ c j)
    {p ε : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hε : 0 ≤ ε)
    (one : p ≤ P.real {w | ∀ j, X (u j) w ≤ -1}) :
    let A := {w | ∀ i, X (t i) w ≤ b i}
    let B := fun d : ℝ => {w | ∀ j, X (u j) w ≤ c j+d}
    P.real (A ∩ B ε) ≤ exp (-log p*min ε 1)*P.real (A ∩ B 0) := by
  let A := {w | ∀ i, X (t i) w ≤ b i}
  let B (d : ℝ) := {w | ∀ j, X (u j) w ≤ c j+d}
  let a := ε/(1+ε)
  let d := 1/(1+ε)
  have den : 0 < 1+ε := by positivity
  have ha : 0 ≤ a := div_nonneg hε den.le
  have hd : 0 ≤ d := div_nonneg zero_le_one den.le
  have hs : a+d=1 := by dsimp [a,d];field_simp;ring
  have he : a ≤ ε := (div_le_iff₀ den).mpr (by nlinarith only [sq_nonneg ε])
  have capped : a ≤ min ε 1 := le_min he ((div_le_iff₀ den).mpr (by linarith))
  have zero : a*(-1) + d*ε = 0 := by dsimp [a,d];field_simp;ring
  have H' := gaussian_block_bridge H hm cen pos t u b c hc (δ:=ε) hp.le ha
    (le_trans capped (min_le_right _ _)) one
  change p^a * P.real (A ∩ B ε) ≤ P.real (A ∩ B (a*(-1)+(1-a)*ε)) at H'
  rw [show 1-a=d by linarith,zero] at H'
  have pp := rpow_pos_of_pos hp a
  calc
    _ ≤ P.real (A ∩ B 0) / p^a := (le_div_iff₀ pp).mpr (by simpa only [mul_comm] using H')
    _ ≤ exp (-log p * min ε 1)*P.real (A ∩ B 0) := by
      rw [div_eq_inv_mul, rpow_def_of_pos hp,← exp_neg]
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      apply exp_le_exp.mpr
      simpa only [neg_mul] using mul_le_mul_of_nonneg_left capped (neg_nonneg.mpr (log_nonpos hp.le h1))

/-- The probability of a near contact in one block, relative to survival
on all blocks, is at most ε times a constant independent of their number,
the barrier heights and the rarity of the conditioning event. -/
theorem gaussian_block_band {Ω ι κ T : Type} [MeasurableSpace Ω] [Countable ι] [Countable κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (H : IsGaussianProcess X P)
    (hm : ∀ t, Measurable (X t)) (cen : ∀ t, ∫ w,X t w ∂P=0) (pos : ∀ t u, 0 ≤ cov[X t,X u;P])
    (t : ι → T) (u : κ → T) (b : ι → ℝ) (c : κ → ℝ) (hc : ∀ j, 0 ≤ c j)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (h1 : ε ≤ 1)
    (one : p ≤ P.real {w | ∀ j, X (u j) w ≤ -1}) :
    let A := {w | ∀ i, X (t i) w ≤ b i}
    let B := fun d : ℝ => {w | ∀ j, X (u j) w ≤ c j+d}
    P.real (A ∩ B 0) - P.real (A ∩ B (-ε)) ≤ (-log p)*ε*P.real (A ∩ B 0) := by
  let A := {w | ∀ i, X (t i) w ≤ b i}
  let B (d : ℝ) := {w | ∀ j, X (u j) w ≤ c j+d}
  have K := gaussian_block_bridge H hm cen pos t u b c hc (δ:=0) hp.le hε h1 one
  change p^ε*P.real (A ∩ B 0) ≤ P.real (A ∩ B (ε*(-1)+(1-ε)*0)) at K
  rw [mul_neg_one,mul_zero,add_zero,rpow_def_of_pos hp] at K
  have V := mul_le_mul_of_nonneg_right (add_one_le_exp (log p*ε)) (show 0≤P.real (A ∩ B 0) from ENNReal.toReal_nonneg)
  nlinarith only [K,V]

#print axioms gaussian_block_bridge
#print axioms gaussian_block_band
#print axioms gaussian_block_price
end KiwiLean.R007.Gaussian

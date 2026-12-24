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
  have hs : a+d=1 := by dsimp [a,d];field_simp
  have he : a ≤ ε := (div_le_iff₀ den).mpr (by nlinarith only [sq_nonneg ε])
  have capped : a ≤ min ε 1 := le_min he ((div_le_iff₀ den).mpr (by linarith))
  have zero : a*(-1) + d*ε = 0 := by dsimp [a,d];field_simp;ring
  have small : p ≤ P.real (B (-1)) := one.trans (measureReal_mono (fun w hw j => (hw j).trans (by linarith [hc j])) (measure_ne_top P _))
  have cap : P.real (A ∩ B ε) ≤ P.real A := measureReal_mono inter_subset_left (measure_ne_top P _)
  have assoc : p*P.real (A ∩ B ε) ≤ P.real (A ∩ B (-1)) := by
    rw [mul_comm]
    exact (mul_le_mul cap small ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
      (countable_association H hm cen pos t u b (fun j => c j+(-1)))
  let q := Sum.elim t u
  let Y : ι ⊕ κ → Ω → ℝ := X ∘ q
  let k := fun (x : ℝ) => Sum.elim b (fun j => c j+x)
  have m (x : ℝ) : {w | ∀ i, Y i w ≤ k x i} = A ∩ B x := by
    ext w
    exact ⟨fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩,
      fun h i => by cases i with | inl i => exact h.1 i | inr j => exact h.2 j⟩
  have k0 : (fun i => a*k (-1) i + d*k ε i) = k 0 := by
    funext z;cases z with
    | inl i =>
      change a*b i+d*b i=b i
      rw [←add_mul,hs,one_mul]
    | inr j =>
      change a*(c j+(-1))+d*(c j+ε)=c j+0
      nlinarith only [zero,congrArg (fun r : ℝ => r*c j) hs]
  have mix := countable_gaussian_pl (H.comp_right q) (fun i => hm (q i)) (fun i => cen (q i)) ha hd hs (k (-1)) (k ε)
  change P.real {w | ∀ i, Y i w ≤ k (-1) i} ^a * P.real {w | ∀ i, Y i w ≤ k ε i} ^d ≤ P.real {w | ∀ i, Y i w ≤ (fun z => a*k (-1) z+d*k ε z) i} at mix
  rw [k0,m,m,m] at mix
  exact block_log_price hp h1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg ha hd hs capped assoc mix

#print axioms gaussian_block_price
end KiwiLean.R007.Gaussian

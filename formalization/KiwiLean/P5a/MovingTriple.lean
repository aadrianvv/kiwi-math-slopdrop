module

public import KiwiLean.P5a.MovingMask

/-! # The three terms of a refinement increment

Each term compares the same node at two different resolutions, using
the same spatial reference block at both resolutions. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {S : ℕ → ℝ} {z : ℕ → ℤ} {n m d : ℕ} {r : ℤ} {c c' : ℝ}

theorem frozen_three {F G H : ℕ → ℝ → ℝ}
    (hF : ∀ t, MemLp (fun ω => F t (Y ω)) 2 μ)
    (hG : ∀ t, MemLp (fun ω => G t (Y ω)) 2 μ)
    (hH : ∀ t, MemLp (fun ω => H t (Y ω)) 2 μ) (n : ℕ) :
    frozenVariance μ Y n (fun t y => F t y + G t y - H t y) ≤
      3 * (frozenVariance μ Y n F + frozenVariance μ Y n G + frozenVariance μ Y n H) := by
  unfold frozenVariance
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hi := (hF t).integrable_sq
  have hj := (hG t).integrable_sq
  have hk := (hH t).integrable_sq
  have h₁ := (((hF t).add (hG t)).sub (hH t)).integrable_sq
  have h₂ := ((hi.add hj).add hk).const_mul 3
  have he := integral_mono h₁ h₂ (by
    intro ω
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [sq_nonneg (F t (Y ω) - G t (Y ω)), sq_nonneg (F t (Y ω) + H t (Y ω)),
      sq_nonneg (G t (Y ω) + H t (Y ω))])
  simp only [Pi.add_apply, Pi.sub_apply] at he
  have hfg : Integrable (fun x => F t (Y x)^2 + G t (Y x)^2) μ := hi.add hj
  rw [integral_const_mul, integral_add hfg hk, integral_add hi hj] at he
  exact he

/-- Finer increment minus coarser one. The reference block may be the
node itself or its parent. -/
noncomputable def cutDelta (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ)
    (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (c c' : ℝ) (P : Finset ℤ)
    (q : ClockNode m) (t : ℕ) (y : ℝ) :=
  let J := canonicalCuts (clock μ Y) S z n r d
  let U := canonicalTarget (clock μ Y) S z n r d
  let F := maskedNoise μ Y S P
  F (J c' m q) (U c' m q) t y - F (J c m q) (U c m q) t y

noncomputable def commonVariance (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ)
    (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (c c' : ℝ) (q : ClockNode m) :=
  let J := canonicalCuts (clock μ Y) S z n r d
  let U := canonicalTarget (clock μ Y) S z n r d
  targetVariance μ Y S (J c m q ∩ J c' m q) (U c m q) (U c' m q)

variable [IsProbabilityMeasure μ]

theorem cutDelta_memLp {j : ℕ} (hY : MemLp Y 2 μ)
    (S : ℕ → ℝ) (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (c c' : ℝ)
    (p : ClockNode m) (q : ClockNode j) (t : ℕ) :
    MemLp (fun ω => cutDelta μ Y S z n r d c c' (block r d p) q t (Y ω)) 2 μ := by
  have hh (I : Finset ℕ) (U : ℕ → ℝ) :
      MemLp (fun ω => maskedNoise μ Y S (block r d p) I U t (Y ω)) 2 μ := by
    by_cases ht : t ∈ I
    · simp only [maskedNoise, ite_eq_left ht]
      exact (memLp_interpolatedNoise hY _ _).sub
        ((blockNoiseAt_weights μ Y (S t) (block_nonempty r d p)
          (show block r d p ⊆ Ico (left r d p) (left r d p + width d m) from subset_refl _)).memLp hY)
    · simp only [maskedNoise, ite_eq_right ht]
      exact memLp_const _
  unfold cutDelta
  exact (hh _ _).sub (hh _ _)

private theorem delta_bound {j : ℕ} (hY : MemLp Y 2 μ) (hμ : ∫ ω, Y ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u) (p : ClockNode m) (q : ClockNode j)
    (hi : canonicalCuts (clock μ Y) S z n r d c j q ⊆ range n)
    (hj : canonicalCuts (clock μ Y) S z n r d c' j q ⊆ range n)
    (hu : ∀ b t, canonicalTarget (clock μ Y) S z n r d b j q t ∈
      Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)))
    (hl : let J := canonicalCuts (clock μ Y) S z n r d
          let L := nodeClock (clock μ Y) S r d p
          (∑ t ∈ J c j q \ J c' j q, L t) + (∑ t ∈ J c' j q \ J c j q, L t) ≤
            16 * c * width d m) :
    frozenVariance μ Y n (cutDelta μ Y S z n r d c c' (block r d p) q) ≤
      commonVariance μ Y S z n r d c c' q +
      8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * width d m * (16 * c * width d m) := by
  have hnn : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  exact (frozen_masked (S := S) hY hμ hpos p hi hj _ _ (hu c) (hu c')).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hl (by positivity)) _)

theorem cutDelta_self (hY : MemLp Y 2 μ) (hμ : ∫ ω, Y ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc' : 0 < c') (hC' : ∀ x, clock μ Y x ≤ c'/2) (hcc : c' ≤ c)
    (hz : Monotone z) (hm : m < d) (p : ClockNode (m+1)) :
    let w := (width d (m+1) : ℝ)
    frozenVariance μ Y n (cutDelta μ Y S z n r d c c' (block r d p) p) ≤
      commonVariance μ Y S z n r d c c' p + 8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * w * (16 * c * w) := by
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hC (x) := (hC' x).trans (div_le_div_of_nonneg_right hcc (by norm_num : (0:ℝ) ≤ 2))
  have hi := canonicalCuts_control hK (hc'.trans_le hcc) hC hz S n r d
  have hj := canonicalCuts_control hK hc' hC' hz S n r d
  apply delta_bound hY hμ hpos p p ((hi.inside m hm p).trans (times_subset _ _ _))
    ((hj.inside m hm p).trans (times_subset _ _ _)) (fun _ t => canonicalTarget_bounds p t)
  exact (hi.refinement_loss hj hK hm p).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem cutDelta_child (hY : MemLp Y 2 μ) (hμ : ∫ ω, Y ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc' : 0 < c') (hC' : ∀ x, clock μ Y x ≤ c'/2) (hcc : c' ≤ c)
    (hz : Monotone z) (hm : m+1 < d) (p : ClockNode (m+1)) (b : Bool) :
    let w := (width d (m+1) : ℝ)
    frozenVariance μ Y n (cutDelta μ Y S z n r d c c' (block r d p) (clockChild p b)) ≤
      commonVariance μ Y S z n r d c c' (clockChild p b) +
        8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * w * (16 * c * w) := by
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hC (x) := (hC' x).trans (div_le_div_of_nonneg_right hcc (by norm_num : (0:ℝ) ≤ 2))
  have hi := canonicalCuts_control hK (hc'.trans_le hcc) hC hz S n r d
  have hj := canonicalCuts_control hK hc' hC' hz S n r d
  let q := clockChild p b
  apply delta_bound hY hμ hpos p q ((hi.inside _ hm q).trans (times_subset _ _ _))
    ((hj.inside _ hm q).trans (times_subset _ _ _)) (fun _ t => child_target_bounds hm p b t)
  have h₁ := (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (hi.inside _ hm q)
      (subset_refl (canonicalCuts (clock μ Y) S z n r d c' (m+2) q)))
    (fun t _ _ => show 0 ≤ parentClock (clock μ Y) S r d q t from blockClock_nonneg hK _ _)).trans
    (hj.loss _ hm q)
  have h₂ := (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (hj.inside _ hm q)
      (subset_refl (canonicalCuts (clock μ Y) S z n r d c (m+2) q)))
    (fun t _ _ => show 0 ≤ parentClock (clock μ Y) S r d q t from blockClock_nonneg hK _ _)).trans
    (hi.loss _ hm q)
  have hs := add_le_add h₁ h₂
  simp only [q, parentClock, clockParent_child] at hs
  refine hs.trans ?_
  rw [width_split hm, Nat.cast_mul, Nat.cast_ofNat]
  have hw := Nat.cast_nonneg (α := ℝ) (width d (m+2))
  linarith only [mul_le_mul_of_nonneg_right hcc hw, mul_nonneg hc'.le hw]

end KiwiLean.P5a.ClockGrid

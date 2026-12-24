import KiwiLean.R412.HostVariables
import KiwiLean.R412.LengthLoad

/-!
# R412: the geometric witness for both diameter inequalities

On the entire target there are at most n² unit interpolating
curves. Inside a ball around any chosen earlier center, use the
three windows per edge. A single bound on the weight of labels
meeting any unit ball proves the sigma and chi budgets, including
the common factor 4 in (L2) and (L4).
-/

set_option autoImplicit false
open MeasureTheory Measure Metric
open scoped ENNReal Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold Finset

variable {X I Y E : Type*}

def DiameterRows (A : Family I X) (f : X → X → ℝ) (B : ℝ) : Prop :=
  ∃ d : I → ℝ, (∀ i ∈ A.labels, 0 ≤ d i) ∧
    (∀ i ∈ A.labels, ∀ x ∈ A.points i, ∀ y ∈ A.points i, f x y ≤ d i) ∧
    ∑ i ∈ A.labels, A.mass i * d i ≤ B

variable [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Fintype X] {G : SimpleGraph X} (F : Interpolation G Y)
  {A : Family I X} {K L s R b : ℝ}

namespace Interpolation

theorem diameter_rows (hw : F.window A L) (hl : 0 ≤ L)
    (hs : 0 < s) {T : Set Y} (ht : MeasurableSet T) {c : ℝ} (hc : 0 ≤ c)
    (hT : hausdorffMeasure 1 T ≤ ENNReal.ofReal c) {d : X → X → ℝ}
    (hd : ∀ i ∈ A.labels, ∀ x ∈ A.points i, ∀ y ∈ A.points i,
      ENNReal.ofReal (d x y) ≤ hausdorffMeasure 1 (F.occupied (A.points i) ∩ T)) :
    DiameterRows A (fun x y => scaled s (d x y)) (L*c/s) := by
  have := F.finite_length
  let f (i : I) := (hausdorffMeasure 1).real (F.occupied (A.points i) ∩ T)
  refine ⟨fun i => f i/s,fun i _ => div_nonneg measureReal_nonneg hs.le,?_,?_⟩
  · intro i hi x hx y hy
    apply (min_le_right ..).trans
    apply div_le_div_of_nonneg_right _ hs.le
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hd i hi x hx y hy)
  · simp only [← mul_div_assoc,← sum_div]
    exact div_le_div_of_nonneg_right ((F.length_budget hw ht).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hc hT) hl)) hs.le

theorem sigma_rows (hb : 1 ≤ b) (hk : 0 < K) (hw : F.window A (K/(100*b))) (hs : 0 < s)
    (hc : ∀ i ∈ A.labels, Joined G (A.points i)) (hn : (Fintype.card X:ℝ)^2 ≤ R) :
    DiameterRows A (F.sigma s) (4*K*R/s) := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨d,h₁,h₂,h₃⟩ := F.diameter_rows hw (by positivity) hs MeasurableSet.univ
    (sq_nonneg _) F.total_length (d := fun x y => dist (F.send x) (F.send y))
    (fun i hi x hx y hy => by
      rw [Set.inter_univ]
      exact direct_length (F.connected (hc i hi)) (F.send_mem hx) (F.send_mem hy))
  have hl : K/(100*b) ≤ 4*K := (div_le_self hk.le (by linarith)).trans (by linarith)
  exact ⟨d,h₁,h₂,h₃.trans (div_le_div_of_nonneg_right
    (mul_le_mul hl hn (sq_nonneg _) (by positivity)) hs.le)⟩

theorem chi_rows [Fintype E] (T : Host Y E)
    (he : (Fintype.card E:ℝ) ≤ b) (hb : 1 ≤ b) (hk : 0 < K)
    (hw : F.window A (K/(100*b))) (hs : 0 < s) (hr : 0 < R)
    (hc : ∀ i ∈ A.labels, Joined G (A.points i)) (z : X) :
    DiameterRows A (F.chi s R z) (4*K*R/s) := by
  have hb' := zero_lt_one.trans_le hb
  have ha := (T.windows (F.send z) (2*R)).some.length
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at ha
  obtain ⟨d,h₁,h₂,h₃⟩ := F.diameter_rows hw (by positivity) hs measurableSet_ball
    (by positivity) ha (d := fun x y => collapse (F.send z) (2*R) (F.send x) (F.send y))
    (fun i hi x hx y hy =>
      collapse_length _ _ (F.connected (hc i hi)) (F.send_mem hx) (F.send_mem hy))
  refine ⟨d,h₁,h₂,h₃.trans (div_le_div_of_nonneg_right ?_ hs.le)⟩
  calc
    _ ≤ K/(100*b) * (b*3*(2*(2*R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (by norm_num)) (by positivity)) (by positivity)
    _ = 3/25*K*R := by field_simp; ring
    _ ≤ 4*K*R := by linarith [mul_pos hk hr]

end Interpolation

end KiwiLean.R412.Adaptive

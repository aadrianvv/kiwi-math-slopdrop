import KiwiLean.P4a.MovingPrefix
import KiwiLean.P4a.MovingProductLaw
import KiwiLean.P4a.MovingAction

/-! The product identity for actual observations, with no restriction
on whether a block boundary is observed. -/
namespace KiwiLean.P4a.Moving

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {X : ℝ → Ω → ℝ} {Z : ℝ → Ω → S} {g : S → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem actual_product (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hz : ∀ s, Measurable (Z s)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (he : ∀ t, X t =ᵐ[P] g ∘ Z t)
    (hfree : SuperDensity (μ.prod μ) (P.map (pair Z 0 1)))
    (A : Set ℝ) (B : ℝ → ℝ) (n : ℕ) {s : ℝ} (hs₀ : 0 ≤ s) :
    P.real (actual X (A ∩ Icc 0 (n+s)) B) =
      ⟪terminalOne μ, BlockProduct.product
        (fun j ↦ transition P (pair Z j 1) μ (actual X (A ∩ Icc j ((j:ℝ)+1)) B)) n
        (terminal (hz n) (hl n).map_eq (actual X (A ∩ Icc n (n+s)) B))⟫ := by
  let U (j : ℕ) := actual X (A ∩ Icc j ((j:ℝ)+1)) B
  let V := actual X (A ∩ Icc n ((n:ℝ)+s)) B
  let q (j : ℕ) := (unitTests A B j).q
  let b (j : ℕ) := (unitTests A B j).b
  let L (j : ℕ) := density P (pair Z j 1) (μ.prod μ) (U j)
  let T (j : ℕ) := transition P (pair Z j 1) μ (U j)
  let v := terminal (hz n) (hl n).map_eq V
  have hh (j : ℕ) := unit_action hs hz hfree j (U j)
  have heq (j : ℕ) : U j =ᵐ[P] block Z g (q j) (b j) j :=
    extract_eq hc he A B j 1
  have hu (j : ℕ) : P.restrict (block Z g (q j) (b j) j) = P.restrict (U j) :=
    Measure.restrict_congr_set (heq j).symm
  have hp (j : ℕ) : (P.restrict (block Z g (q j) (b j) j)).map
      (fun ω ↦ (Z j ω,Z ((j:ℝ)+1) ω)) =
        (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (L j p)) := by
    rw [hu j]
    exact (hh j).2
  let r := extract A B n s
  have hV : V =ᵐ[P] block Z g r.q r.b n := extract_eq hc he A B n s
  have ht : (P.restrict (block Z g r.q r.b n)).map (Z n) = μ.withDensity (liftPos v) := by
    rw [Measure.restrict_congr_set hV.symm]
    exact terminal_law (hz n) (hl n).map_eq V
  have h := prefix_terminal hm hs hz hl hg q b (fun j ↦ (unitTests A B j).times)
    L T (fun j ↦ (hh j).1) hp n r.q r.b (fun i ↦ (r.times i).1)
    (terminal_nonneg (hz n) (hl n).map_eq V) ht
  have hactual := prefix_tail hc he A B n hs₀
  exact (congrArg ENNReal.toReal (measure_congr hactual)).trans h

#print axioms actual_product
end
end KiwiLean.P4a.Moving

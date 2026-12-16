import KiwiLean.R404.ReservoirMeanBracket
import KiwiLean.R404.ReservoirUniformRecords

/-! Uniform §9 over the choice of good exterior record and physical
lattice scale. The mean bracketing is inferred from the ordinary
fourth-moment budget and upper-tail law; the exact tilt and lattice
atom follow from the verified original-law theorem. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators

namespace KiwiLean.R404

structure ReservoirRecordRow (k : ℕ) (A B α β : ℝ) (δ : ℝ≥0∞) (g : ℝ → ℝ) where
  scale : ℝ
  scale_pos : 0 < scale
  window_one : 1 ≤ Real.pi*scale
  target : ℕ
  exterior : ℕ
  exterior_le : exterior ≤ target
  law : Fin (k+1) → Measure ℕ
  probabilities : ∀ i, IsProbabilityMeasure (law i)
  tail_lower : ∀ i, i ≠ 0 → δ ≤ law i {n : ℕ | 4*A*scale ≤ (n:ℝ)}
  fourth_int : ∀ i, Integrable (fun n : ℕ => ((n:ℝ)/scale)^4) (law i)
  fourth_sum : (∑ i, ∫ n : ℕ, ((n:ℝ)/scale)^4 ∂law i) ≤ B*((k:ℝ)+1)
  lower_bracket : (exterior:ℝ) + scale*(((k:ℝ)+1)+B*((k:ℝ)+1)) ≤ (target:ℝ)
  upper_bracket : (target:ℝ) ≤ 2*(A*scale)*(k:ℝ)
  near : ∀ i u c, |u| ≤ 1 → ‖centeredPhaseMean (law i) (u/scale) c‖ ≤ 1-α*u^2
  far : ∀ i u c, i ≠ 0 → 1 ≤ |u| → |u| ≤ Real.pi*scale →
    ‖centeredPhaseMean (law i) (u/scale) c‖ ≤ 1-β
  retained : ∀ u c, 1 ≤ |u| → |u| ≤ Real.pi*scale →
    ‖centeredPhaseMean (law 0) (u/scale) c‖ ≤ ‖g u‖

theorem uniform_original_atom_of_record_rows
    {X : ℕ → Type*} [∀ k, Nonempty (X k)]
    {A B α β : ℝ} {δ : ℝ≥0∞} {g : ℝ → ℝ}
    (rows : ∀ k, X k → ReservoirRecordRow k A B α β δ g)
    (hg : Integrable g volume) (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hB : 0 ≤ B) (hδ : δ ≠ 0) :
    let D := (1+δ⁻¹).toReal
    ∀ᶠ k : ℕ in atTop, ∀ x : X k,
      let r := rows k x
      letI := r.probabilities
      Real.sqrt (2*Real.pi) /
        (4*Real.pi*(Real.sqrt ((1+16*D*B)*((k:ℝ)+1))*r.scale)*D^k) ≤
          reservoirProductMass r.law (r.target-r.exterior) := by
  dsimp only
  apply eventually_forall_records
  intro f
  let r (k : ℕ) := rows k (f k)
  let P (k : ℕ) := (r k).law
  have instP : ∀ k i, IsProbabilityMeasure (P k i) := fun k i => (r k).probabilities i
  let L (k : ℕ) := (r k).scale
  let n (k : ℕ) := (r k).target-(r k).exterior
  let tail (k : ℕ) (_i : Fin (k+1)) : Set ℕ := {j : ℕ | 4*A*L k ≤ (j:ℝ)}
  have hMean (k : ℕ) :=
    record_mean_bracket_from_upper_tail (P k) (0 : Fin (k+1)) (r k).scale_pos
      (W := (r k).exterior) (A := A) (target := (r k).target) (U := B*((k:ℝ)+1))
      (by positivity) (r k).fourth_int (r k).fourth_sum
      (fun i hi => ne_of_gt ((pos_iff_ne_zero.mpr hδ).trans_le ((r k).tail_lower i hi)))
      (by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using (r k).lower_bracket)
      (by simpa only [Fintype.card_fin,Nat.add_sub_cancel] using (r k).upper_bracket)
  have hc (k : ℕ) : (n k:ℝ) = ((r k).target:ℝ)-((r k).exterior:ℝ) :=
    Nat.cast_sub (r k).exterior_le
  have hStart (k : ℕ) : (∑ i, ∫ j : ℕ, (j:ℝ) ∂P k i) ≤ (n k:ℝ) := by
    rw [hc k]
    linarith only [(hMean k).2.1]
  have hEnd (k : ℕ) : (n k:ℝ) ≤ ∑ i, keptReservoirMean (0 : Fin (k+1))
      (fun i => ∫ j : ℕ, (j:ℝ) ∂P k i)
      (fun i => ∫ j : ℕ, (j:ℝ) ∂ProbabilityTheory.cond (P k i) (tail k i)) (1/2) i := by
    rw [hc k]
    have H := (hMean k).2.2
    change ((r k).target:ℝ) ≤ ((r k).exterior:ℝ) + _ at H
    exact sub_le_iff_le_add.mpr (H.trans_eq (add_comm _ _))
  exact reservoir_original_atom_lower_of_records P n L (fun _ => 0) tail g hg hα hβ hβ1 hB hδ
    (fun k => (r k).scale_pos) (fun k => (r k).window_one) (fun _ => Fintype.card_fin _)
    (fun k i hi => (r k).tail_lower i hi) (fun k => (hMean k).1) (fun k => (r k).fourth_int)
    (fun k => by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using (r k).fourth_sum)
    hStart hEnd (fun k => (r k).near) (fun k => (r k).far) (fun k => (r k).retained)

#print axioms uniform_original_atom_of_record_rows
end KiwiLean.R404

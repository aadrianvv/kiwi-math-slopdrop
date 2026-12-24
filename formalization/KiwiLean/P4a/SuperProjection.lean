import KiwiLean.P4a.FiniteSuper
import KiwiLean.P4a.SuperLimit
import KiwiLean.P4a.PairProjection

/-! Lift the enlarged finite correlation estimate through an exhaustive
sequence of projections. Only the finite determinant bounds are required. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Matrix Real KiwiLean.P4a.Finite
open scoped ENNReal
noncomputable section

variable {ι : Type} {κ : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    {μ ν : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem projected_super (e : ∀ n, κ n → ι) (A : ∀ n, Matrix (κ n) (κ n) ℝ)
    (hmono : ∀ n m, n ≤ m → ∀ i, ∃ j, e m j = e n i)
    (hgen : ∀ i : ι, ∃ n j, e n j = i)
    (hμ : ∀ n, HasLaw (pairRestrict (e n)) (base (κ n ⊕ κ n)) μ)
    (hν : ∀ n, HasLaw (pairRestrict (e n)) (law (joint (A n))) ν)
    (hpd : ∀ n, (joint (A n)).PosDef)
    (hdet : ∀ n, (joint (A n)).det ≤ 1)
    (hl : ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ (joint (A n)).det)
    (hs : ∃ c δ : ℝ, 1 < c ∧ 0 < δ ∧ ∀ n, (joint (c • A n)).PosDef ∧
      δ ≤ (joint (c • A n)).det) : SuperDensity μ ν := by
  obtain ⟨d,hd,h0⟩ := hl
  obtain ⟨c,δ,hc,hδ,he⟩ := hs
  let u := fun n ↦ pairRestrict (e n)
  let F : Filtration ℕ (inferInstance : MeasurableSpace ((ι → ℝ) × (ι → ℝ))) :=
    ⟨observed u,pair_mono hmono,fun n ↦ (pairRestrict_meas _).comap_le⟩
  let f := fun (n : ℕ) x ↦ ratio (joint (A n)) (u n x)
  have hm : StronglyAdapted F f := fun n ↦
    ((ratio_continuous _).measurable.comp (comap_measurable (u n))).stronglyMeasurable
  refine cylinder_super (F := F) (C := d⁻¹) (K := exp (-log δ / 2))
    (B := exp ((-c*log d-log δ)/2)) (pair_generated hgen) hm (fun _ _ ↦ exp_pos _)
    ?_ (sub_pos.mpr hc) ?_ (by linarith : 2 < c+1) ?_ ?_
  · intro n
    have hg : Measurable (fun x ↦ likelihood (joint (A n)) x ^ 2) :=
      (likelihood_measurable _).pow_const _
    have hh := joint_l2 (hpd n)
    rw [← (hμ n).map_eq,lintegral_map hg (pairRestrict_meas _)] at hh
    exact hh.trans_le (ENNReal.ofReal_le_ofReal (by simpa only [one_div] using one_div_le_one_div_of_le hd (h0 n)))
  · intro n
    have hg : Measurable (fun x ↦ negMoment (c-1) (ratio (joint (A n)) x)) :=
      (measurable_negMoment _).comp (ratio_continuous _).measurable
    have hh := joint_negative_bound hc (hpd n) (hdet n) (he n).1 hδ (he n).2
    rw [← (hμ n).map_eq,lintegral_map hg (pairRestrict_meas _)] at hh
    exact hh
  · intro n
    have hg : Measurable (fun x ↦ likelihood (joint (A n)) x ^ (c+1)) :=
      (likelihood_measurable _).pow_const _
    have hh := joint_positive_bound hc (hpd n) hd (h0 n) (he n).1 hδ (he n).2
    rw [← (hμ n).map_eq,lintegral_map hg (pairRestrict_meas _)] at hh
    exact hh
  · intro n D hD
    obtain ⟨B,hB,rfl⟩ : ∃ B, MeasurableSet B ∧ pairRestrict (e n) ⁻¹' B = D := hD
    rw [← Measure.map_apply (pairRestrict_meas _) hB,(hν n).map_eq,law_withDensity (hpd n),
      withDensity_apply _ hB,← (hμ n).map_eq,
      setLIntegral_map hB (likelihood_measurable _) (pairRestrict_meas _)]
    rfl

#print axioms projected_super
end
end KiwiLean.P4a

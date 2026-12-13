import Mathlib

/-! Upper Minkowski dimension via a power bound for internal covering
numbers at all sufficiently small positive radii. The Hausdorff comparison
uses minimal finite covers at those same radii, with no countability or
measurability assumption on the set. -/
namespace KiwiLean.P5d
open MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section

variable {X : Type*} [EMetricSpace X] {S : Set X} {d C : ℝ} {ε : ℝ≥0}

def PolynomialCover (S : Set X) (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
    (coveringNumber ε S : ℝ≥0∞) ≤ ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^d)

/-- The upper Minkowski dimension, in the infimum-of-exponents form. -/
def upperMinkowski (S : Set X) : ℝ≥0∞ :=
  sInf {y | ∃ d : ℝ, 0 ≤ d ∧ PolynomialCover S d ∧ ENNReal.ofReal d = y}

theorem PolynomialCover.upperMinkowski_le (h : PolynomialCover S d) (hd : 0 ≤ d) :
    upperMinkowski S ≤ ENNReal.ofReal d :=
  sInf_le ⟨d,hd,h,rfl⟩

private theorem finite_radius
    (h : (coveringNumber ε S : ℝ≥0∞) ≤ ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^d)) :
    coveringNumber ε S ≠ ⊤ :=
  ENat.toENNReal_ne_top.mp (ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top))

private theorem radius_diam (x : X) (ε : ℝ≥0) :
    ediam (closedEBall x ε) ≤ ENNReal.ofReal (2*(ε:ℝ)) := by
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_coe_nnreal] using
      (ediam_closedEBall_le (x := x) (r := (ε:ℝ≥0∞)))

private theorem radius_cost [Fintype (minimalCover ε S)] (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hε : 0 < ε)
    (h : (coveringNumber ε S : ℝ≥0∞) ≤ ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^d)) :
    ∑ i : ↥(minimalCover ε S), ediam (closedEBall i.val ε) ^ d ≤
      ENNReal.ofReal (C * (2:ℝ)^d) := by
  have hn := finite_radius h
  rw [← encard_minimalCover hn,← Set.coe_fintypeCard,ENat.toENNReal_coe] at h
  have hε' : 0 < (ε:ℝ) := by exact_mod_cast hε
  calc
    _ ≤ ∑ _i : ↥(minimalCover ε S), (ENNReal.ofReal (2*(ε:ℝ))) ^ d :=
      Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (radius_diam i.val ε) hd)
    _ = (Fintype.card ↥(minimalCover ε S) : ℝ≥0∞) * ENNReal.ofReal ((2*(ε:ℝ))^d) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hd]
    _ ≤ ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^d) * ENNReal.ofReal ((2*(ε:ℝ))^d) :=
      mul_le_mul_left h _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,
        ← Real.mul_rpow (by positivity) (by positivity),
        show (ε:ℝ)⁻¹ * (2*(ε:ℝ)) = 2 by field_simp]

theorem PolynomialCover.dimH_le (h : PolynomialCover S d) (hd : 0 ≤ d) :
    dimH S ≤ ENNReal.ofReal d := by
  borelize X
  obtain ⟨C,hC,η,hη,h⟩ := h
  let r (ε : ℝ≥0) := ENNReal.ofReal (2*(ε:ℝ))
  have ht : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have hx : Continuous (fun ε : ℝ≥0 ↦ 2*(ε:ℝ)) := continuous_const.mul NNReal.continuous_coe
    have hr : Continuous r := ENNReal.continuous_ofReal.comp hx
    simpa [r] using ((hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  let _ : ∀ ε : ℝ≥0, Fintype ↥(minimalCover ε S) := fun _ ↦ finite_minimalCover.fintype
  let T (ε : ℝ≥0) (i : ↥(minimalCover ε S)) := closedEBall i.val (ε:ℝ≥0∞)
  have he : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, 0 < ε ∧ ε < η := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)] with ε h₁ h₂
    exact ⟨h₁,h₂⟩
  have hc : ∀ᶠ ε in 𝓝[>] (0:ℝ≥0), S ⊆ ⋃ i, T ε i := by
    filter_upwards [he] with ε hε
    intro x hx
    obtain ⟨y,hy,hh⟩ := isCover_minimalCover (finite_radius (h ε hε.1 hε.2)) hx
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hh⟩
  have hm := hausdorffMeasure_le_liminf_sum d S r ht T
    (Eventually.of_forall (fun ε i ↦ radius_diam i.val ε)) hc
  have hu : hausdorffMeasure d S ≤ ENNReal.ofReal (C * (2:ℝ)^d) := by
    refine hm.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [he] with ε hε
    exact radius_cost hd hC hε.1 (h ε hε.1 hε.2)
  let b : ℝ≥0 := ⟨d,hd⟩
  have hk : dimH S ≤ (b:ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (d := b) (ne_of_lt (hu.trans_lt ENNReal.ofReal_lt_top))
  rwa [← ENNReal.ofReal_coe_nnreal] at hk

theorem dimH_le_upperMinkowski (S : Set X) : dimH S ≤ upperMinkowski S := by
  refine le_sInf ?_
  rintro _ ⟨d,hd,h,rfl⟩
  exact h.dimH_le hd

#print axioms PolynomialCover.upperMinkowski_le
#print axioms dimH_le_upperMinkowski
end
end KiwiLean.P5d
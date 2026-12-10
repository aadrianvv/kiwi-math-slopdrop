import KiwiLean.Nill.Wave1_1OffsetCells
import KiwiLean.Nill.Wave1_1BasisDual
import Mathlib.Order.PiLex
import Mathlib.Algebra.Module.ZLattice.Covolume

open MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal
namespace KiwiLean.Wave1_1

set_option maxHeartbeats 1600000 in
/-- For an actual basis lattice the count is bounded by the Lebesgue volumes
of the two dilations divided by the volume of its fundamental domain. -/
theorem basis_lattice_width_count
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [LinearOrder I] [WellFoundedLT I]
    (b : Module.Basis I ℝ E)
    (p : E) (K : Set E) (counted : Finset (Submodule.span ℤ (Set.range b)).toAddSubgroup)
    (R w r δ : ℝ)
    (hR : 0 < R) (hw : 0 < w) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hK : Convex ℝ K) (hcounted : ∀ i, i ∈ counted ↔ (i : E) - p ∈ K)
    (hout : ∀ x ∈ K, ‖x‖ ≤ R) (hin : ∀ v : E, ‖v‖ ≤ r → v ∈ K)
    (hwidth : ∀ u ∈ integerDual (Submodule.span ℤ (Set.range b)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ K, ∃ z ∈ K, w ≤ ⟪u, y - z⟫_ℝ)
    (hδbound : Real.sqrt (coverConstantSq (Module.finrank ℝ E)) * (2 * R) / w ≤ δ * r) :
    (volume (ZSpan.fundamentalDomain b))⁻¹ * volume ((1 - δ) • K) ≤
      (counted.card : ℝ≥0∞) ∧
      (counted.card : ℝ≥0∞) ≤
        (volume (ZSpan.fundamentalDomain b))⁻¹ * volume ((1 + δ) • K) := by
  classical
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable L := (inferInstance : Countable (Submodule.span ℤ (Set.range b)))
  let tile := ZSpan.fundamentalDomain b
  let c : L →+ E := L.subtype
  let q : ℝ≥0∞ := volume tile
  let μ : Measure E := q⁻¹ • volume
  have hq0 : q ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
  have hqtop : q ≠ ⊤ := by
    exact ne_top_of_le_ne_top b.parallelepiped.isCompact.measure_ne_top
      (measure_mono (ZSpan.fundamentalDomain_subset_parallelepiped b))
  have : Measure.IsAddHaarMeasure μ :=
    Measure.IsAddHaarMeasure.smul volume (by simp [hqtop]) (by simp [hq0])
  have hunit : μ tile = 1 := by
    change (q⁻¹ • volume) tile = _
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hq0 hqtop
  have htile : IsAddFundamentalDomain L tile μ := ZSpan.isAddFundamentalDomain' b μ
  have hpres (g : L) : MeasurePreserving (fun x : E => g +ᵥ x) μ μ :=
    measurePreserving_vadd g μ
  have hact (g : L) (x : E) : g +ᵥ x = x + c g := add_comm _ _
  let key (g : L) : Lex (I → ℝ) := toLex (fun j => b.repr (g : E) j)
  have hkey : Function.Injective key := by
    intro x y h
    apply Subtype.ext
    apply b.repr.injective
    ext j
    exact congrArg (fun a : Lex (I → ℝ) => a j) h
  let : LinearOrder L := LinearOrder.lift' key hkey
  have horder (x y z : L) : x + z < y + z ↔ x < y := by
    change Pi.Lex (· < ·) (· < ·) (ofLex (key (x+z))) (ofLex (key (y+z))) ↔
      Pi.Lex (· < ·) (· < ·) (ofLex (key x)) (ofLex (key y))
    simp only [Pi.Lex, key, Pi.ofLex_apply, Pi.toLex_apply, AddSubgroup.coe_add, map_add,
      Finsupp.add_apply, add_left_inj, add_lt_add_iff_right]
  have hfinite (x : E) (D : ℝ) : {i : L | dist x (c i) ≤ D}.Finite := by
    have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := x) (r := D))
    apply (hf.preimage (f := (c : L → E)) (Set.injOn_of_injective Subtype.val_injective)).subset
    intro i hi
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hi), i.property⟩
  have hc : c.range = L := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact i.property
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  have hs : Submodule.span ℝ (c.range : Set E) = ⊤ := by rw [hc]; exact ZSpan.span_top b
  have hd : Submodule.span ℝ (integerDual c.range : Set E) = ⊤ := by
    rw [hc]; exact basis_integerDual_span b
  have hw' : ∀ u ∈ integerDual c.range, u ≠ 0 →
      ∃ y ∈ K, ∃ z ∈ K, w ≤ ⟪u, y - z⟫_ℝ := by rw [hc]; exact hwidth

  have hcover (x : E) : ∃ i : L, dist x (c i) ≤ δ * r := by
    obtain ⟨z, hz, hdist⟩ := covering_by_lattice_width c.range K R w hR hw hs hd hout hw' x
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, by rw [hi]; exact hdist.trans hδbound⟩
  have hball (v : E) (hv : ‖v‖ ≤ δ * r) : v ∈ δ • K := by
    refine ⟨δ⁻¹ • v, hin _ ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
      have hu : δ⁻¹ * ‖v‖ ≤ δ⁻¹ * (δ * r) :=
        mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hδ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at hu
    · change δ • (δ⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have Z := nearestCell_count_sandwich_offset μ c p (measurePreserving_add_right μ p)
    hact hpres horder hfinite tile htile hunit K counted (δ * r) δ hK hδ.le hδ₁
    hcounted hcover hball

  simpa only [μ, q, tile, Measure.smul_apply, smul_eq_mul] using Z

#print axioms basis_lattice_width_count
end KiwiLean.Wave1_1


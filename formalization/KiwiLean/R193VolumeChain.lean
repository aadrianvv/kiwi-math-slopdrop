import KiwiLean.R193GridMeasure
import KiwiLean.R193SectionVolume

/-!
# R193 §3: normalized-volume chain through the same lattice sections

The original width factors telescope along actual successive primitive
restrictions. The last subspace is the same one to which the small-covering
state and the endpoint count comparisons apply.
-/

open Module MeasureTheory Measure Set
open scoped BigOperators Classical ENNReal NNReal Pointwise

namespace KiwiLean.R193VolumeChain

open R193UpperCollision (Space LatticeSpanned closedPolar)
open R193LargeVolume (sectionLattice BodyWidthLower)
open R193LargeVolumeGrid (standardLattice latticeIn restrictSubspace RestrictionState
  latticeIn_spans_iff exists_restriction_state exists_short_restriction)
open R193GridMeasure (latticeIn_isZLattice)
open R193SectionVolume (MidpointDifferenceVolumeBound normalized_section_volume_of_midpoint_difference)
open R193Minima (SpansWithLatticePoints initialMinimaProduct successiveMinimum
  polar_successiveMinimum_one_le)

variable {n : ℕ}

/-- The exact external equal-volume Brunn–Minkowski instance, only on
kernels in the actual standard-grid chain. -/
def UniformMidpointDifference (n : ℕ) : Prop :=
  ∀ (H : Submodule ℝ (Space n)) (f : Dual ℝ H) (ν : Measure f.ker),
    ν.IsAddHaarMeasure → MidpointDifferenceVolumeBound ν

/-- Volume per covolume of the actual body in this actual section.
The ratio is independent of Haar normalization. -/
noncomputable def sectionNormalizedVolume (K : Set (Space n)) (H : Submodule ℝ (Space n)) : ℝ :=
  (addHaar : Measure H).real (H.subtype ⁻¹' K) / ZLattice.covolume (latticeIn H) (addHaar : Measure H)

section HaarTransport

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private theorem normalized_volume_eq_of_haar (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ ν : Measure V)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (A : Set V) :
    μ.real A / ZLattice.covolume L μ = ν.real A / ZLattice.covolume L ν := by
  let c := addHaarScalarFactor μ ν
  have hp : (0 : ℝ) < c := by exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have hEq : μ = c • ν := isAddLeftInvariant_eq_smul μ ν
  have hA : μ.real A = (c : ℝ) * ν.real A := by rw [hEq, measureReal_nnreal_smul_apply]
  let b := Free.chooseBasis ℤ L
  have hμ := ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)
  have hν := ZLattice.covolume_eq_measure_fundamentalDomain L ν (ZLattice.isAddFundamentalDomain b ν)
  have hCov : ZLattice.covolume L μ = (c : ℝ) * ZLattice.covolume L ν := by
    rw [hμ, hν, hEq, measureReal_nnreal_smul_apply]
  rw [hA, hCov, mul_div_mul_left _ _ hp.ne']

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem map_measurePreserving (e : V ≃L[ℝ] W) (μ : Measure W) :
    MeasurePreserving e (μ.map e.symm) μ := by
  refine ⟨e.continuous.measurable, ?_⟩
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
  have hId : (e ∘ e.symm : W → W) = id := funext e.apply_symm_apply
  rw [hId, Measure.map_id]

private theorem normalized_volume_transport (L : Submodule ℤ W)
    [DiscreteTopology L] [IsZLattice ℝ L] (e : V ≃L[ℝ] W)
    (μ : Measure W) [μ.IsAddHaarMeasure] (A : Set W) (hA : MeasurableSet A) :
    (μ.map e.symm).real (e ⁻¹' A) /
        ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) (μ.map e.symm) =
      μ.real A / ZLattice.covolume L μ := by
  let ν := μ.map e.symm
  have : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ
  have he : MeasurePreserving e ν μ := map_measurePreserving e μ
  rw [he.measureReal_preimage hA.nullMeasurableSet, ZLattice.covolume_comap L μ ν he]

end HaarTransport

set_option backward.isDefEq.respectTransparency.types false in
private noncomputable def restrictionCoordinates (H : Submodule ℝ (Space n)) (f : Dual ℝ H) :
    f.ker ≃L[ℝ] restrictSubspace H f := by
  let e : f.ker ≃ₗ[ℝ] restrictSubspace H f :=
    Submodule.equivMapOfInjective H.subtype H.subtype_injective f.ker
  exact LinearEquiv.toContinuousLinearEquiv
    (𝕜 := ℝ) (E := f.ker) (F := restrictSubspace H f) e

set_option backward.isDefEq.respectTransparency.types false in
/-- Exact volume drop to the same, concretely chosen kernel. This
passes through transport of the quotient-normalized Haar measure. -/
theorem sectionNormalizedVolume_le_width_mul_restriction (K : Set (Space n))
    (hK : IsCompact K) (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K)
    (hMid : UniformMidpointDifference n)
    (H : Submodule ℝ (Space n)) (hLat : LatticeSpanned H)
    (f : Dual ℝ H) (hf : R193LargeVolume.IntegralOn (latticeIn H) f)
    (hPrim : R193LargeVolume.PrimitiveOn (latticeIn H) f)
    (hLat' : LatticeSpanned (restrictSubspace H f))
    {h : ℝ} (hh : 0 ≤ h) (hUp : ∀ x ∈ H.subtype ⁻¹' K, |f x| ≤ h) :
    sectionNormalizedVolume K H ≤ 2*h * sectionNormalizedVolume K (restrictSubspace H f) := by
  let H' := restrictSubspace H f
  let e : f.ker ≃L[ℝ] H' := restrictionCoordinates H f
  let A := H.subtype ⁻¹' K
  let A' := H'.subtype ⁻¹' K
  let μ := addHaar (G := H)
  let μ' := addHaar (G := H')
  let ν : Measure f.ker := μ'.map e.symm
  have : IsZLattice ℝ (latticeIn H) := latticeIn_isZLattice H hLat
  have : IsZLattice ℝ (latticeIn H') := latticeIn_isZLattice H' hLat'
  have hν : ν.IsAddHaarMeasure := by
    change (μ'.map (e.symm : H' → f.ker)).IsAddHaarMeasure
    exact ContinuousLinearEquiv.isAddHaarMeasure_map (E := H') (F := f.ker) (R := ℝ) (S := ℝ)
      (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) e.symm μ'
  have hA : IsCompact A :=
    (H.isClosedEmbedding_subtype H.closed_of_finiteDimensional).isCompact_preimage hK
  have hA' : MeasurableSet A' := continuous_subtype_val.measurable hK.isClosed.measurableSet
  obtain ⟨v, hv, hv1⟩ := hPrim
  have hDrop := normalized_section_volume_of_midpoint_difference (latticeIn H) A hA
    (hConv.linear_preimage H.subtype) (fun x hx => hSym (x : Space n) hx)
    f hf hv hv1 μ ν hh hUp (hMid H f ν hν)
  have hΓ : ZLattice.comap ℝ (E := H') (F := f.ker)
      (latticeIn H') e.toLinearMap = sectionLattice (latticeIn H) f := by
    ext x
    change ((e x : H') : Space n) ∈ standardLattice n ↔ ((x : H) : Space n) ∈ standardLattice n
    rfl
  have hAP : e ⁻¹' A' = f.ker.subtype ⁻¹' A := rfl
  have hRatio := normalized_volume_transport (V := f.ker) (W := H') (latticeIn H') e μ' A' hA'
  rw [hAP, hΓ] at hRatio
  exact hDrop.trans_eq (congrArg (fun t : ℝ => 2*h*t) hRatio)

private theorem sectionNormalizedVolume_nonneg (K : Set (Space n)) (H : Submodule ℝ (Space n)) :
    0 ≤ sectionNormalizedVolume K H :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem sectionNormalizedVolume_top_eq (K : Set (Space n)) (hK : IsCompact K) :
    sectionNormalizedVolume K (⊤ : Submodule ℝ (Space n)) =
      (volume : Measure (Space n)).real K / ZLattice.covolume (standardLattice n) volume := by
  let H : Submodule ℝ (Space n) := ⊤
  let e : H ≃L[ℝ] Space n := Submodule.topEquiv.toContinuousLinearEquiv
  let μ := volume (α := Space n)
  let ν := μ.map e.symm
  have hν : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ
  have hZ : ZLattice.comap ℝ (standardLattice n) e.toLinearMap = latticeIn H := rfl
  have hA : e ⁻¹' K = H.subtype ⁻¹' K := rfl
  have : IsZLattice ℝ (latticeIn H) := ⟨by
    rw [← hZ]
    exact IsZLattice.span_top (K := ℝ)⟩
  have hRatio := normalized_volume_transport (standardLattice n) e μ K hK.isClosed.measurableSet
  rw [hA, hZ] at hRatio
  exact (normalized_volume_eq_of_haar (latticeIn H) addHaar ν _).trans hRatio

/-- Select the same section for both the exact product of normalized
volume drops and the width/cover state. The only volume comparison
hypothesis is the equal-volume Brunn–Minkowski input. -/
theorem exists_restriction_volume_chain (K : Set (Space n)) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSpan : SpansWithLatticePoints K) (hMid : UniformMidpointDifference n) (j : ℕ) (hj : j ≤ n) :
    ∃ H : Submodule ℝ (Space n), RestrictionState K j H ∧
      (volume : Measure (Space n)).real K / ZLattice.covolume (standardLattice n) volume ≤
        (2 : ℝ)^j * initialMinimaProduct (closedPolar K) j * sectionNormalizedVolume K H := by
  induction j with
  | zero =>
      obtain ⟨H, hState⟩ := exists_restriction_state K hK hConv hSym hOrigin hSpan 0 (Nat.zero_le _)
      have hH : H = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have hn : Module.finrank ℝ H = n-0 := hState.2.1
        simpa only [Nat.sub_zero, Module.finrank_fin_fun] using hn)
      exact ⟨H, hState, by rw [hH, sectionNormalizedVolume_top_eq K hK]; simp [initialMinimaProduct]⟩
  | succ i ih =>
      have hi : i < n := by omega
      obtain ⟨H, ⟨hLat, hDim, hLo⟩, hPrev⟩ := ih hi.le
      obtain ⟨f, h, hPos, hBound, hHi, hf, hPrim, hUp, _, _, hLat', hDim', hLo'⟩ :=
        exists_short_restriction K hK hConv hSym hOrigin H hLat hi hDim hLo
      let H' := restrictSubspace H f
      have hState : RestrictionState K (i+1) H' := by
        refine ⟨hLat', hDim', ?_⟩
        intro w hw hw0 r hr
        have hCmp : successiveMinimum (closedPolar K) 0 / (2 : ℝ)^(i+1) ≤ h/2 := by
          rw [pow_succ, ← div_div]
          exact div_le_div_of_nonneg_right hBound (by norm_num)
        exact hCmp.trans (hLo' w hw hw0 r hr)
      have hDrop := sectionNormalizedVolume_le_width_mul_restriction K hK hConv hSym hMid H
        hLat f hf hPrim hLat' hPos.le hUp
      have hNonneg : 0 ≤ (2 : ℝ)^i * initialMinimaProduct (closedPolar K) i := by
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg (fun k hk => zero_le_one.trans
          (polar_successiveMinimum_one_le hSym hK hSpan ((Finset.mem_range.mp hk).trans hi)))
      refine ⟨H', hState, hPrev.trans ?_⟩
      calc
        _ ≤ (2 : ℝ)^i * initialMinimaProduct (closedPolar K) i *
            (2*h * sectionNormalizedVolume K H') :=
          mul_le_mul_of_nonneg_left hDrop hNonneg
        _ ≤ (2 : ℝ)^i * initialMinimaProduct (closedPolar K) i *
            (2*successiveMinimum (closedPolar K) i * sectionNormalizedVolume K H') := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hHi (by norm_num)) (sectionNormalizedVolume_nonneg K H')) hNonneg
        _ = _ := by simp only [initialMinimaProduct, Finset.prod_range_succ, pow_succ]; ring

end KiwiLean.R193VolumeChain

import KiwiLean.R033.MarkTight
/-! Genuine weak cluster compactness on a countable product even when
each coordinate's event-price only holds eventually, with both its
cutoff and its constant allowed to depend on the observable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology

theorem compact_of_eventual_coordinate_squares {ι X:Type*} [Countable ι] [TopologicalSpace X]
    [T2Space X] [IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (P:ℕ→ProbabilityMeasure (ι→X))(R:ι→Measure X)[∀i,IsProbabilityMeasure (R i)]
    (C:ι→ℝ) (c0:∀i,0≤C i)
    (price:∀i,∀U:Set X,MeasurableSet U→∀ᶠ n in atTop,
      ((P n:Measure (ι→X)).real ((fun z:ι→X=>z i) ⁻¹' U))^2≤C i*(R i).real U):
    IsCompact (closure (Set.range P)):=by
  classical
  apply isCompact_closure_of_isTightMeasureSet
  apply tight_of_block_compacts
  intro i δ d
  let eval:=fun z:ι→X=>z i
  have mev:Measurable eval:=measurable_pi_apply i
  let b:ℝ:=(δ:ℝ)^2/(1+C i)
  have cp:0<1+C i:=by linarith only [c0 i]
  have dp:0<(δ:ℝ):=by exact_mod_cast d
  have bp:0<b:=div_pos (pow_pos dp 2) cp
  obtain ⟨K,kc,small⟩:=isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=R i)) (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr bp)
  have sk:(R i).real Kᶜ≤b:=by
    simpa only [Measure.real,ENNReal.toReal_ofReal bp.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (small (R i) (mem_singleton _))
  obtain ⟨N,hn⟩:=eventually_atTop.1 (price i Kᶜ kc.isClosed.measurableSet.compl)
  have later(n:ℕ)(h:N≤n):(P n:Measure (ι→X)) (eval ⁻¹' Kᶜ)≤(δ:ℝ≥0∞):=by
    have H:((P n:Measure (ι→X)).real (eval ⁻¹' Kᶜ))^2≤C i*b:=(hn n h).trans (mul_le_mul_of_nonneg_left sk (c0 i))
    have eq:(1+C i)*b=(δ:ℝ)^2:=by dsimp only [b];field_simp [cp.ne']
    have A:(P n:Measure (ι→X)).real (eval ⁻¹' Kᶜ)≤(δ:ℝ):=by
      nlinarith only [H,eq,bp,dp,sq_nonneg ((P n:Measure (ι→X)).real (eval ⁻¹' Kᶜ)-(δ:ℝ)),measureReal_nonneg (μ:=(P n:Measure (ι→X))) (s:=eval ⁻¹' Kᶜ)]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp A
  have one(j:Fin N):∃L:Set X,IsCompact L ∧ (P j.val:Measure (ι→X)) (eval ⁻¹' Lᶜ)≤(δ:ℝ≥0∞):=by
    let V:=(P j.val:Measure (ι→X)).map eval
    obtain ⟨L,lc,hL⟩:=isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ:=V)) (δ:ℝ≥0∞) (ENNReal.coe_pos.mpr d)
    refine ⟨L,lc,?_⟩
    rw [←Measure.map_apply mev lc.isClosed.measurableSet.compl]
    exact hL V (mem_singleton _)
  choose L lc lsmall using one
  let M:=K∪⋃j:Fin N,L j
  refine ⟨M,kc.union (isCompact_iUnion lc),?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  by_cases hn':N≤n
  · exact (measure_mono (Set.preimage_mono (Set.compl_subset_compl_of_subset (show K⊆M from subset_union_left)))).trans (later n hn')
  · let j:Fin N:=⟨n,lt_of_not_ge hn'⟩
    have s:L j⊆M:=(Set.subset_iUnion (fun j:Fin N=>L j) j).trans subset_union_right
    exact (measure_mono (Set.preimage_mono (Set.compl_subset_compl_of_subset s))).trans (lsmall j)

#print axioms compact_of_eventual_coordinate_squares
end KiwiLean.R033

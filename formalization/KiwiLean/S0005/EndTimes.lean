import KiwiLean.S0005.TraceEnds

/-! # Cut times approaching one give the small terminal pieces -/
namespace KiwiLean.S0005.Ends
open Set Metric Filter Topology
set_option autoImplicit false

def CutTimes (w : PathSpace) : Prop :=
  ∃ᶠ s in 𝓝[<] (1:unitInterval),
    ∀ u v, u ≤ s → s ≤ v → w u = w v → u = s ∧ v = s

theorem CutTimes.tail {w : PathSpace} (h : CutTimes w) : TailCuts w := by
  intro ε pos
  obtain ⟨δ,dp,bd⟩ := Metric.continuousAt_iff.mp (w.continuous.continuousAt (x := 1)) ε pos
  have a : ∀ᶠ s in 𝓝[<] (1:unitInterval), 0 < s ∧ s < 1 ∧ dist s 1 < δ :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show (0:unitInterval) < 1 from zero_lt_one)),
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:unitInterval) dp)] with s h1 h0 b
      exact ⟨h0,h1,b⟩
  obtain ⟨s,c,lo,hi,ds⟩ := (h.and_eventually a).exists
  refine ⟨w '' Iic s,w '' Ici s,w s,
    (isClosed_Iic.isCompact.image w.continuous).isClosed,
    (isClosed_Ici.isCompact.image w.continuous).isClosed,?_,?_,?_,?_,?_⟩
  · rw [← image_union,Iic_union_Ici,image_univ]
  · ext y
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,⟨v,hv,e⟩⟩
      exact congrArg w (c u v hu hv e.symm).1
    rintro rfl
    exact ⟨⟨s,self_mem_Iic,rfl⟩,⟨s,self_mem_Ici,rfl⟩⟩
  · refine ⟨⟨0,lo.le,rfl⟩,?_⟩
    rintro ⟨v,hv,e⟩
    exact lo.ne (c _ _ lo.le hv e.symm).1
  · refine ⟨⟨1,hi.le,rfl⟩,?_⟩
    rintro ⟨u,hu,e⟩
    exact hi.ne' (c _ _ hu hi.le e).2
  rintro _ ⟨t,ht,rfl⟩
  apply bd
  refine lt_of_le_of_lt ?_ ds
  change dist (t:ℝ) (1:ℝ) ≤ dist (s:ℝ) (1:ℝ)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr t.property.2),
    abs_of_nonpos (sub_nonpos.mpr s.property.2)]
  linarith [show (s:ℝ) ≤ (t:ℝ) from ht]

#print axioms CutTimes.tail
end KiwiLean.S0005.Ends

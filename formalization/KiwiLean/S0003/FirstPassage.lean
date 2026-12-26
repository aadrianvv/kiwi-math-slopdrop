import KiwiLean.S0003.Coverage

/-! First passage to open or closed continuum coverage. Infima need not be attained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {M Ω ι α : Type*} [PseudoMetricSpace M]

def times (X : Ω → ℝ → M) (r : ℝ) (strict : Bool) (w : Ω) : Set ℝ :=
  {t | 0 ≤ t ∧ w ∈ covered X t r strict}

def passage (X : Ω → ℝ → M) (r : ℝ) (strict : Bool) (t : ℝ) : Set Ω :=
  {w | ∀ u > t, w ∈ covered X u r strict ∧ 0 ≤ u}

lemma from_cover {X : Ω → ℝ → M} {t r : ℝ} {strict : Bool} (ht : 0 ≤ t) :
    covered X t r strict ⊆ passage X r strict t := by
  intro w h u hu
  refine ⟨?_,ht.trans hu.le⟩
  intro z
  obtain ⟨a,ha,e⟩ := h z
  exact ⟨a,⟨ha.1,ha.2.trans hu.le⟩,e⟩

lemma passage_iff {X : Ω → ℝ → M} {w : Ω} {r t : ℝ} {strict : Bool}
    (h : (times X r strict w).Nonempty) :
    w ∈ passage X r strict t ↔ sInf (times X r strict w) ≤ t := by
  constructor
  · intro p
    have bd : BddBelow (times X r strict w) := ⟨0,fun _ e => e.1⟩
    refine le_of_forall_gt_imp_ge_of_dense fun u hu => ?_
    exact csInf_le bd ⟨(p u hu).2,(p u hu).1⟩
  · intro p u hu
    obtain ⟨v,hv,lt⟩ := exists_lt_of_csInf_lt h (p.trans_lt hu)
    exact from_cover hv.1 hv.2 u lt

variable [LinearOrder α] [MeasurableSpace Ω]

theorem passage_limit {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {X : ι → Ω → ℝ → M} {r b a : ι → ℝ} {l : Filter ι}
    (scale : ∀ᶠ i in l, 0 < a i) (large : Tendsto b l atTop)
    (test : ∀ x : ℝ, Tested α P X (fun i => (b i + x) / a i) r l (exp (-x)))
    (strict : Bool) (x : ℝ) :
    Tendsto (fun i => (P i).real (passage (X i) (r i) strict ((b i + x) / a i))) l
      (𝓝 (exp (-exp (-x)))) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [scale, large.eventually (eventually_ge_atTop (-x)),
      ((test x).limit strict).eventually (lt_mem_nhds hy)] with i hi hb h
    exact h.trans_le (measureReal_mono (from_cover (div_nonneg (by linarith) hi.le)))
  · intro y hy
    have H : Tendsto (fun u : ℝ => exp (-exp (-u))) (𝓝[>] x) (𝓝 (exp (-exp (-x)))) :=
      (show Continuous (fun u : ℝ => exp (-exp (-u))) by fun_prop).continuousWithinAt
    have J : ∀ᶠ z : ℝ in 𝓝[>] x, x < z := self_mem_nhdsWithin
    obtain ⟨z,hz,hzy⟩ := (J.and (H.eventually (gt_mem_nhds hy))).exists
    filter_upwards [scale, ((test z).limit strict).eventually (gt_mem_nhds hzy)] with i hi h
    apply lt_of_le_of_lt _ h
    refine measureReal_mono ?_
    exact fun w hw => (hw ((b i + z)/a i) (div_lt_div_of_pos_right (by linarith) hi)).1

#print axioms passage_limit

end KiwiLean.S0003

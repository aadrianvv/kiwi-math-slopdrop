import KiwiLean.P5e.AdaptiveTail
import KiwiLean.P5e.RangeMonitor

/-! A translation-invariant segment test for use on normalized pieces.
The segment may depend on the resolution, with no bound on its slope,
location or displacement. -/
namespace KiwiLean.P5e
open Filter MeasureTheory Real
open scoped Topology
noncomputable section

def segmentTest (w ε : ℝ) (X : ℝ → Plane) : Prop :=
  ∃ p d : Plane, w ≤ d.1 ∧ Adaptive X p d ε

theorem Adaptive.enlarge {X : ℝ → Plane} {p d : Plane} {s t : ℝ}
    (h : Adaptive X p d s) (hst : s ≤ t) : Adaptive X p d t := by
  obtain ⟨l,u,v,hu,hl,hg,hw⟩ := h
  exact ⟨l,u,v,hu,hl,fun i hi ↦
    ⟨(hg i hi).1,(hg i hi).2.1.trans hst,(hg i hi).2.2⟩,fun i hi ↦
      ⟨(hw i hi).1,(hw i hi).2.1,(hw i hi).2.2.1.trans hst,(hw i hi).2.2.2.trans hst⟩⟩

theorem segment_in_box {w ε : ℝ} {m : ℕ} {X : ℝ → Plane}
    (hm : 4 ≤ m) (hw : 1/(m:ℝ) ≤ w) (hε : ε ≤ 1) (ht : ε ≤ tolerance m)
    (hs : segmentTest w ε X) (h : ¬ Range.Escape ((m:ℝ)^2/32) X) :
    adaptiveBad m X := by
  obtain ⟨p,d,hd,ha⟩ := hs
  refine ⟨p,d,?_,ha.enlarge ht⟩
  obtain ⟨l,u,v,hu,hl,_,hx⟩ := ha
  have hr : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hb (i : ℕ) (hi : i ≤ l) :
      |p.1+u i*d.1| ≤ (m:ℝ)/2 ∧ |p.2+u i*d.2| ≤ (m:ℝ)/2 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hx i hi
    have hh : radial (X (v i)) ≤ 2*((m:ℝ)^2/32) :=
      not_lt.mp (fun hc ↦ h ⟨v i,h₁,h₂,hc⟩)
    have haxis {x y z : ℝ} (hz : |x-z| ≤ ε) (hxy : x^2+y^2 ≤ 2*((m:ℝ)^2/32)) :
        |z| ≤ (m:ℝ)/2 := by
      obtain ⟨ha,hb⟩ := abs_le.mp (hz.trans hε)
      have hm' : |x| ≤ (m:ℝ)/4 := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [sq_abs]
        linarith only [hxy,sq_nonneg y]
      obtain ⟨hc,hd⟩ := abs_le.mp hm'
      rw [abs_le]
      constructor <;> linarith
    unfold radial at hh
    exact ⟨haxis h₃ hh,haxis h₄ (by rw [add_comm]; exact hh)⟩
  have hp := hb 0 (Nat.zero_le _)
  have he := hb l le_rfl
  simp only [hu,zero_mul,add_zero] at hp
  simp only [hl,one_mul] at he
  have hdiff {x y : ℝ} (hx : |x| ≤ (m:ℝ)/2) (hy : |x+y| ≤ (m:ℝ)/2) : |y| ≤ m := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hp.1.trans (by linarith),hp.2.trans (by linarith),hdiff hp.1 he.1,hdiff hp.2 he.2,
    hw.trans hd⟩

namespace PlanarLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ)
include H

theorem segment_small {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, ε ≤ δ → μ.real {ω | segmentTest w ε (X ω)} < η := by
  have hh : Tendsto (fun m : ℕ ↦ exp 1 * (64 * ((m:ℝ)⁻¹)^2) + exp (-(m:ℝ))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun m : ℕ ↦ exp (-(m:ℝ))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (((tendsto_inv_atTop_nhds_zero_nat.pow 2).const_mul (64:ℝ)).const_mul
      (exp 1)).add h₁
  obtain ⟨m,hm,hu,he,hr⟩ := ((eventually_ge_atTop (4:ℕ)).and
    ((tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds hw)).and
      ((hh.eventually (gt_mem_nhds hη)).and H.adaptive_tail))).exists
  have hp : 0 < m := by omega
  refine ⟨min 1 (tolerance m),lt_min zero_lt_one (tolerance_pos hp),fun ε hε ↦ ?_⟩
  let T := (m:ℝ)^2/32
  have hs : {ω | segmentTest w ε (X ω)} ⊆
      {ω | Range.Escape T (X ω)} ∪ {ω | adaptiveBad m (X ω)} := by
    intro ω hω
    exact or_iff_not_imp_left.mpr (segment_in_box hm (by rw [one_div]; exact hu.le)
      (le_min_iff.mp hε).1 (le_min_iff.mp hε).2 hω)
  have hq := Range.escape_bound H (show 0 < T by unfold T; positivity)
  have hd : 2/T = 64 * ((m:ℝ)⁻¹)^2 := by unfold T; field_simp; norm_num
  rw [hd] at hq
  exact ((measureReal_mono hs (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hq hr))).trans_lt he

end PlanarLaw
#print axioms PlanarLaw.segment_small
end
end KiwiLean.P5e
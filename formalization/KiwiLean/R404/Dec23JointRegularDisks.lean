import KiwiLean.R404.ShortcutGoodRadii
import Mathlib.MeasureTheory.Measure.Real
/-! A common radius can be chosen for countably many signed ordinary laws
and terminal pairs, inside any prescribed padding interval. With a fixed
finite family, simultaneous correctness on a coupling follows from the
individual original mismatch probabilities, without independence. -/
noncomputable section
namespace KiwiLean.R404
open Set Filter Real Metric MeasureTheory
open scoped ENNReal Topology Classical symmDiff

theorem shared_right_good_radius {κ:Type*} [Countable κ] (prob:κ→ℝ→ℝ)(mono:∀j,Monotone (prob j))
    {a b:ℝ}(ab:a<b):∃r∈Ioo a b,∀j,ShortcutRightGood (prob j) r:=by
  have all:∀ᵐ r ∂(volume:Measure ℝ),∀j,ShortcutRightGood (prob j) r:=ae_all_iff.2 (fun j=>ae_shortcutRightGood (mono j))
  by_contra! none
  have dis:∀ᵐ r ∂(volume:Measure ℝ),r∉Ioo a b:=all.mono (fun x hx inside=>by
    obtain ⟨j,wrong⟩:=none x inside
    exact wrong (hx j))
  have empty:volume (Ioo a b)=0:=measure_eq_zero_iff_ae_notMem.2 dis
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at empty
  exact (sub_pos.mpr ab).not_ge empty

theorem joint_finite_event_mismatch {κ Ω J:Type*} [Fintype κ] [MeasurableSpace Ω] {l:Filter J}
    (μ:J→Measure Ω) [∀j,IsFiniteMeasure (μ j)] (A B:J→κ→Set Ω)
    (small:∀i,Tendsto (fun j=>(μ j).real (A j i ∆ B j i)) l (𝓝 0)):
    Tendsto (fun j=>(μ j).real {ω|∃i,¬(ω∈A j i ↔ ω∈B j i)}) l (𝓝 0):=by
  have h (j:J):{ω|∃i,¬(ω∈A j i ↔ ω∈B j i)}⊆⋃i,(A j i ∆ B j i):=by
    rintro ω ⟨i,wrong⟩
    refine mem_iUnion.mpr ⟨i,mem_symmDiff.mpr ?_⟩
    by_cases v:ω∈A j i
    · exact Or.inl ⟨v,fun b=>wrong ⟨fun _=>b,fun _=>v⟩⟩
    · exact Or.inr ⟨by by_contra b;exact wrong ⟨fun e=>(v e).elim,fun e=>(b e).elim⟩,v⟩
  apply squeeze_zero' (Eventually.of_forall (fun _=>measureReal_nonneg)) (Eventually.of_forall (fun j=>
    (measureReal_mono (h j)).trans (measureReal_iUnion_fintype_le _)))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _=>small j)

#print axioms shared_right_good_radius
#print axioms joint_finite_event_mismatch
end KiwiLean.R404
end

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
/-! # One-sided cap transfer costs only the physical outer crossing deficit

For a positive Boolean corridor witness (the constituent events can be
either color on the SAME sample), each interior crossing is included in
one common upper cap test also containing its physical-boundary crossing.
No lower approximation and no price of the interior crossing alone is
required.  This estimate remains true after intersection with any ring
conditioning event. It does not assert that a given family of geometric
corridors already exhausts the radial four-bank event. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory
def positivePanel {Ω ι:Type*} (P:ι→Set Ω) (r:Set ι→Prop) : Set Ω :=
  {w|r {i|w∈P i}}
theorem one_sided_cap_price {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ:Measure Ω) [IsFiniteMeasure μ] (G:Set Ω) (E F U:ι→Set Ω)
    (em:∀i,MeasurableSet (E i)) (eu:∀i,E i⊆U i) (fu:∀i,F i⊆U i)
    (r:Set ι→Prop) (positive:∀{s t:Set ι},s ⊆ t → r s → r t) :
    μ.real (G∩positivePanel F r) ≤ μ.real (G∩positivePanel E r) +
      ∑ i, (μ.real (U i)-μ.real (E i)) := by
  let B:=⋃i,U i\E i
  have cap : μ.real B ≤ ∑i, (μ.real (U i)-μ.real (E i)) := by
    calc μ.real B ≤ ∑i,μ.real (U i\E i) := measureReal_iUnion_fintype_le _
         _ = _ := Finset.sum_congr rfl fun i _=>measureReal_sdiff (eu i) (em i)
  have sub : G∩positivePanel F r ⊆ (G∩positivePanel E r)∪B := by
    intro w hw
    by_cases b:w∈B
    · exact .inr b
    refine .inl ⟨hw.1,positive (s:={i|w∈F i}) (t:={i|w∈E i}) ?_ hw.2⟩
    intro i fi
    by_contra miss
    exact b (mem_iUnion.mpr ⟨i,fu i fi,miss⟩)
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl cap))
theorem conditioned_cap_price {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ:Measure Ω) [IsFiniteMeasure μ] (G:Set Ω) (E F U:ι→Set Ω)
    (em:∀i,MeasurableSet (E i)) (eu:∀i,E i⊆U i) (fu:∀i,F i⊆U i)
    (r:Set ι→Prop) (positive:∀{s t:Set ι},s ⊆ t → r s → r t) {ε:ℝ}
    (gp:0<μ.real G) (gap:∑ i, (μ.real (U i)-μ.real (E i))≤ε*μ.real G) :
    μ.real (G∩positivePanel F r)/μ.real G ≤ μ.real (G∩positivePanel E r)/μ.real G + ε := by
  have sum:=(one_sided_cap_price μ G E F U em eu fu r positive).trans (add_le_add le_rfl gap)
  rw [div_le_iff₀ gp,add_mul,div_mul_cancel₀ _ gp.ne']
  exact sum
#print axioms one_sided_cap_price
#print axioms conditioned_cap_price
end KiwiLean.R404.RingTransfer


import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-! Regularity of an arbitrary finite Boolean switching network. Each edge,
port and time bit is an inequality in continuous data. No independence
between the coordinates or mark locations and the critical clusters is
required. A single level works across every Poisson count, even though
the underlying spaces and measures are different count by count. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSRead
variable {X I:Type*} [TopologicalSpace X]

def bits (f:I→X→ℝ) (r:I→ℝ) (x:X) (i:I):Bool:=decide (f i x<r i)
def accepts (graph:(I→Bool)→Prop) (f:I→X→ℝ) (r:I→ℝ):Set X:={x|graph (bits f r x)}

theorem bits_locally_fixed [Finite I] (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (r:I→ℝ) {x:X}
    (away:∀i,f i x≠r i):∀ᶠ y in 𝓝 x,bits f r y=bits f r x:=by
  have move:∀i,∀ᶠ y in 𝓝 x,bits f r y i=bits f r x i:=by
    intro i;rcases (away i).lt_or_gt with lo|hi
    · filter_upwards [(cf i).continuousAt.eventually (eventually_lt_nhds lo)] with z hz
      simp only [bits,decide_eq_true hz,decide_eq_true lo]
    · filter_upwards [(cf i).continuousAt.eventually (eventually_gt_nhds hi)] with z hz
      simp only [bits,decide_eq_false hz.not_gt,decide_eq_false hi.not_gt]
  filter_upwards [Filter.eventually_all.mpr move] with y H
  exact funext H

theorem frontier_subset_ties [Finite I] (graph:(I→Bool)→Prop) (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (r:I→ℝ):
    frontier (accepts graph f r) ⊆ ⋃i,{x|f i x=r i}:=by
  intro x hx;by_contra missed
  have free:∀i,f i x≠r i:=fun i h=>missed (mem_iUnion.mpr ⟨i,h⟩)
  let A:=accepts graph f r
  have loc:=bits_locally_fixed f cf r free
  by_cases a:x∈A
  · have near:A∈𝓝 x:=by
      filter_upwards [loc] with y H;change graph (bits f r y);rw [H];exact a
    exact (mem_interior_iff_notMem_frontier a).mp (mem_interior_iff_mem_nhds.mpr near) hx
  · have near:Aᶜ∈𝓝 x:=by
      filter_upwards [loc] with y H;change ¬graph (bits f r y);rw [H];exact a
    have nowhere: x∉frontier Aᶜ:=(mem_interior_iff_notMem_frontier (show x∈Aᶜ from a)).mp (mem_interior_iff_mem_nhds.mpr near)
    exact nowhere (by simpa only [frontier_compl] using hx)

theorem graph_null_frontier [Finite I] [MeasurableSpace X] (μ:Measure X) (graph:(I→Bool)→Prop)
    (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (r:I→ℝ) (clean:∀i,μ {x|f i x=r i}=0):
    μ (frontier (accepts graph f r))=0:=
  measure_mono_null (frontier_subset_ties graph f cf r) (measure_iUnion_null clean)

theorem common_across_counts {Ω:ℕ→Type*} [∀n,MeasurableSpace (Ω n)] (μ:∀n,Measure (Ω n)) [∀n,SFinite (μ n)]
    {K:ℕ→Type*} [∀n,Countable (K n)] (f:∀n,K n→Ω n→ℝ) (me:∀n i,Measurable (f n i))
    {a b:ℝ} (ab:a<b):∃r∈Ioo a b,∀n i,μ n {x|f n i x=r}=0:=by
  let B:=fun n (i:K n)=>{r:ℝ|0<μ n {x|f n i x=r}}
  have count:(⋃n,⋃i,B n i).Countable:=Set.countable_iUnion (fun n=>Set.countable_iUnion (fun i=>Measure.countable_meas_level_set_pos (me n i)))
  have miss:¬Ioo a b⊆⋃n,⋃i,B n i:=fun h=>ab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (count.mono h))
  obtain ⟨r,rr,good⟩:=Set.not_subset.mp miss
  refine ⟨r,rr,fun n i=>?_⟩
  by_contra nz
  exact good (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,pos_iff_ne_zero.mpr nz⟩⟩)

#print axioms graph_null_frontier
#print axioms common_across_counts
end KiwiLean.R404.GPSRead

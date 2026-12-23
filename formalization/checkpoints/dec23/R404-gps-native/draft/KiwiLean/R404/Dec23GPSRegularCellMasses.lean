import KiwiLean.R404.Dec23GPSRegularGrid
import KiwiLean.R404.Dec23GPSFixedCellMass

/-! Literal shift of a countable family of half-open grid cells. A single
translation chosen *after* fixing all annuli makes every restriction a
continuity set of every random unmarked pivotal measure; its mass then
converges on an arbitrary common coupling, including at the zero measure. -/
noncomputable section
open Real MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace KiwiLean.R404.GPSRead
variable {Z Ω:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z] [MeasurableSpace Ω]

def strip (f:Z→ℝ) (d t:ℝ) (i:ℤ):Set Z:=f ⁻¹' Ico (t+d*(i:ℝ)) (t+d*((i+1:ℤ):ℝ))
def rectCell (f g:Z→ℝ) (d t:ℝ) (i:ℤ×ℤ):Set Z:=strip f d t i.1∩strip g d t i.2

omit [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z] in
theorem in_strip (f:Z→ℝ) {d:ℝ} (pos:0<d) (t:ℝ) (i:ℤ) (z:Z):
    z∈strip f d t i ↔ ⌊(f z-t)/d⌋=i:=by
  change (_≤_ ∧ _<_) ↔ _
  rw [Int.floor_eq_iff,le_div_iff₀ pos,div_lt_iff₀ pos,Int.cast_add,Int.cast_one]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

omit [Nonempty Z] [BorelSpace Z] in
theorem null_strip {m:Measure Z} {f:Z→ℝ} (cf:Continuous f) {d:ℝ} (pos:0<d) (t:ℝ)
    (null:∀k:ℤ,m {z|f z-d*(k:ℝ)=t}=0) (k:ℤ):m (frontier (strip f d t k))=0:=by
  let L:=fun i:ℤ=>{z|f z-d*(i:ℝ)=t}
  have edge:t+d*(k:ℝ)<t+d*((k+1:ℤ):ℝ):=by push_cast;linarith
  have sub:frontier (strip f d t k) ⊆ L k ∪ L (k+1):=by
    intro z hz
    have H:=cf.frontier_preimage_subset (Ico (t+d*(k:ℝ)) (t+d*((k+1:ℤ):ℝ))) hz
    rw [frontier_Ico edge] at H
    rcases (show f z=t+d*(k:ℝ) ∨ f z=t+d*((k+1:ℤ):ℝ) from H) with A|B
    · exact Or.inl (show f z-d*(k:ℝ)=t by linarith only [A])
    · exact Or.inr (show f z-d*((k+1:ℤ):ℝ)=t by linarith only [B])
  exact measure_mono_null sub (measure_union_null (null _) (null _))

theorem all_cell_masses {H:Type*} {l:Filter H} (μ:Measure Ω) [IsProbabilityMeasure μ]
    (M:ℕ→H→Ω→FiniteMeasure Z) (m:ℕ→Ω→FiniteMeasure Z) (hm:∀n,Measurable (m n))
    (conv:∀n,∀ᵐ w ∂μ,Tendsto (fun j=>M n j w) l (𝓝 (m n w)))
    (f:Bool→Z→ℝ) (cf:∀k,Continuous (f k)) {d a b:ℝ} (pos:0<d) (ab:a<b):
    ∃t∈Ioo a b,∀ᵐ w ∂μ,∀n i,
      (m n w:Measure Z) (frontier (rectCell (f false) (f true) d t i))=0 ∧
      Tendsto (fun j=>(M n j w:Measure Z).real (rectCell (f false) (f true) d t i)) l
        (𝓝 ((m n w:Measure Z).real (rectCell (f false) (f true) d t i))):=by
  let g:=fun (k:Bool×ℤ) (z:Z)=>f k.1 z-d*(k.2:ℝ)
  obtain ⟨t,rt,generic⟩:=regular_random_grids μ m hm g (fun k=>(cf k.1).measurable.sub measurable_const) ab
  refine ⟨t,rt,?_⟩
  filter_upwards [generic,ae_all_iff.mpr conv] with w H weak n i
  have good (j:Bool) (k:ℤ): (m n w:Measure Z) (frontier (strip (f j) d t k))=0:=
    null_strip (cf j) pos t (fun h=>H n (j,h)) k
  have sub: frontier (rectCell (f false) (f true) d t i)⊆frontier (strip (f false) d t i.1)∪frontier (strip (f true) d t i.2):=
    (frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)
  have no:=measure_mono_null sub (measure_union_null (good _ _) (good _ _))
  exact ⟨no,finite_cell_mass (weak n) _ no⟩

#print axioms all_cell_masses
end KiwiLean.R404.GPSRead

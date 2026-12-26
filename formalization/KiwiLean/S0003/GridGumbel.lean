import KiwiLean.S0003.GridMoments
/-! Genuine continuum Gumbel CDF reduction with overlapping charts,
duplicate labels and completely dependent vacancy indicators. Each
radius and starting point may use a different probability space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset Filter MeasureTheory Set Real
open scoped Topology

def repEvent {I X Ω : Type*} [LinearOrder I] [PseudoMetricSpace X]
    (s : Finset I) (f : I→X) (trace : Ω→Set X) (r range : ℝ) (i : I) : Set Ω :=
  {z | i ∈ representatives s f (trace z) r range}

/-- Only the original finite collection of site-hit events must be measurable. -/
theorem repEvent_meas {I X Ω : Type*} [LinearOrder I] [PseudoMetricSpace X] [MeasurableSpace Ω]
    (s : Finset I) (f : I→X) (trace : Ω→Set X) (r range : ℝ)
    (meas : ∀j∈s, MeasurableSet {z | ∃y∈trace z,dist (f j) y≤r}) {i:I} (hi:i∈s) :
    MeasurableSet (repEvent s f trace r range i) := by
  classical
  let T := s.filter fun j => j < i ∧ dist (f j) (f i)≤range
  let A := fun j=>{z | ∃y∈trace z,dist (f j) y≤r}
  have eq : repEvent s f trace r range i = (A i)ᶜ ∩ jointEvent A T := by
    ext z
    change (i∈representatives s f (trace z) r range) ↔ _
    rw [mem_representatives]
    simp only [hi,true_and,Set.mem_inter_iff,Set.mem_compl_iff,jointEvent,Set.mem_iInter,T,mem_filter]
    constructor
    · rintro ⟨neg,h⟩
      exact ⟨neg,fun j hJ => h j hJ.1 hJ.2.1 hJ.2.2⟩
    · rintro ⟨neg,h⟩
      exact ⟨neg,fun j hj lt near => h j ⟨hj,lt,near⟩⟩
  rw [eq]
  exact (meas i hi).compl.inter (jointEvent_meas T fun j hj => meas j (mem_filter.mp hj).1)

theorem rep_count_is_actual {I X Ω : Type*} [LinearOrder I] [PseudoMetricSpace X]
    (s:Finset I) (f:I→X) (trace:Ω→Set X) (r range:ℝ) (z:Ω) :
    cellCount s (repEvent s f trace r range) z = (representatives s f (trace z) r range).card := by
  classical
  unfold cellCount
  congr 1
  ext i
  simp only [mem_filter]
  change (i∈s ∧ i∈representatives s f (trace z) r range) ↔ _
  exact ⟨fun h=>h.2,fun h=>⟨(mem_representatives.mp h).1,h⟩⟩

theorem actual_rep_void_limit {ι X : Type*} [PseudoMetricSpace X] (F:Filter ι)
    {I Ω:ι→Type*} [∀i,LinearOrder (I i)] [∀i,MeasurableSpace (Ω i)]
    (μ:∀i,Measure (Ω i)) [∀i,IsProbabilityMeasure (μ i)]
    (s:∀i,Finset (I i)) (site:∀i,I i→X) (trace:∀i,Ω i→Set X)
    (r range:ι→ℝ) (a:ℝ)
    (meas : ∀i j,j∈s i→MeasurableSet {z | ∃y∈trace i z,dist (site i j) y≤r i})
    (joint : ∀k,Tendsto (fun i=> ∑t∈(s i).powersetCard k,
      (μ i).real (jointEvent (repEvent (s i) (site i) (trace i) (r i) (range i)) t))
      F (𝓝 (a^k/k.factorial))) :
    Tendsto (fun i => (μ i).real {z | representatives (s i) (site i) (trace i z) (r i) (range i)=∅})
      F (𝓝 (exp (-a))) := by
  have v := genuine_joint_void_limit F μ s (fun i=>repEvent (s i) (site i) (trace i) (r i) (range i))
    (fun i _ hj=>repEvent_meas _ _ _ _ _ (meas i) hj) a joint
  apply v.congr
  intro i
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq,rep_count_is_actual,Finset.card_eq_zero]

/-- The order of the two limits is fixed: each finite mesh has its own near-
and far-cluster intensity, and only afterwards is the mesh refined. -/
theorem continuum_gumbel_from_grid_limits {ι X:Type*} [PseudoMetricSpace X] (F:Filter ι)
    {Ω:ι→Type*} [∀i,MeasurableSpace (Ω i)] (μ:∀i,Measure (Ω i)) [∀i,IsProbabilityMeasure (μ i)]
    (target:Set X) (trace:∀i,Ω i→Set X) (r:ι→ℝ)
    {I:ℕ→ι→Type*} [∀k i,LinearOrder (I k i)] (s:∀k i,Finset (I k i)) (site:∀k i,I k i→X)
    (h range:ℕ→ι→ℝ) (inside:∀k i j,j∈s k i→site k i j∈target)
    (net:∀k i x,x∈target→∃j∈s k i,dist x (site k i j)≤h k i)
    (a b:ℕ→ℝ) (x:ℝ) (ae:Tendsto a atTop (𝓝 (exp (-x)))) (be:Tendsto b atTop (𝓝 (exp (-x))))
    (small:∀k,Tendsto (fun i=>(μ i).real {z|
      representatives (s k i) (site k i) (trace i z) (r i-h k i) (range k i)=∅}) F (𝓝 (exp (-a k))))
    (large:∀k,Tendsto (fun i=>(μ i).real {z|
      representatives (s k i) (site k i) (trace i z) (r i) (range k i)=∅}) F (𝓝 (exp (-b k)))) :
    Tendsto (fun i=>(μ i).real {z|covered target (trace i z) (r i)}) F (𝓝 (exp (-exp (-x)))) := by
  have sa:=Real.continuous_exp.continuousAt.tendsto.comp ae.neg
  have sb:=Real.continuous_exp.continuousAt.tendsto.comp be.neg
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨k,hk⟩:= (sa.eventually_const_lt hl).exists
    filter_upwards [(small k).eventually_const_lt hk] with i hi
    apply hi.trans_le
    exact measureReal_mono (fun z hz=>(grid_cover_sandwich _ _ _ (trace i z) _ _ _ (inside k i) (net k i)).1 hz)
      (measure_ne_top (μ i) _)
  · intro u hu
    obtain ⟨k,hk⟩:= (sb.eventually_lt_const hu).exists
    filter_upwards [(large k).eventually_lt_const hk] with i hi
    apply lt_of_le_of_lt _ hi
    exact measureReal_mono (fun z hz=>(grid_cover_sandwich _ _ _ (trace i z) _ _ _ (inside k i) (net k i)).2 hz)
      (measure_ne_top (μ i) _)

#print axioms actual_rep_void_limit
#print axioms continuum_gumbel_from_grid_limits
end KiwiLean.S0003

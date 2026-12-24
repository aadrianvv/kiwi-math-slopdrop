import KiwiLean.R404.Dec24MovingRawClock
/-! A weak state law converging along every moving raw tilt actually
depends continuously on the limiting tilt; convergence is uniform on
each compact tilt range for each fixed continuous real observable.  No
additional GPS time regularity or rate of convergence is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter GPSMarks
open scoped Topology
theorem continuous_roaming_limit {E:Type*} [TopologicalSpace E] [RegularSpace E]
    {law:Mesh→E}{Q:ℝ→E} (weak:∀ t,Tendsto law (linearWindow t) (𝓝 (Q t))) :
    Continuous Q := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (closed_nhds_basis (Q t)).tendsto_right_iff.mpr
  rintro V ⟨nb,cl⟩
  have large:law ⁻¹' V∈linearWindow t:=weak t nb
  obtain ⟨a,ma,b,mb,inc⟩:=mem_inf_iff_superset.mp large
  obtain ⟨A,hA,hx⟩:=Filter.mem_comap.mp ma
  obtain ⟨B,hB,hy⟩:=Filter.mem_comap.mp mb
  filter_upwards [eventually_mem_nhds_iff.mpr hB] with u hu
  apply cl.mem_of_tendsto (weak u)
  filter_upwards [(radius_in_linearWindow u).eventually hA,(raw_in_linearWindow u).eventually hu] with x h k
  exact inc ⟨hx h,hy k⟩

theorem uniform_roaming_observable {E:Type*} [TopologicalSpace E] [RegularSpace E]
    {law:Mesh→E}{Q:ℝ→E} (weak:∀ t,Tendsto law (linearWindow t) (𝓝 (Q t)))
    {F:E→ℝ}(cont:Continuous F){K:Set ℝ}(compact:IsCompact K){e:ℝ}(ep:0<e) :
    ∃ M:ℕ,∀ x:Mesh,(M:ℝ)≤x.1.val → rawNormalized x∈K → 
       |F (law x)-F (Q (rawNormalized x))|<e := by
  by_contra! h
  choose x size inv bad using h
  obtain ⟨t,_,j,js,arr⟩:=compact.tendsto_subseq inv
  have size' : Tendsto (fun n=>(x n).1.val) atTop atTop :=
    tendsto_atTop_mono size tendsto_natCast_atTop_atTop
  have joint:Tendsto (fun n=>x (j n)) atTop (linearWindow t):=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (size'.comp js.tendsto_atTop),tendsto_comap_iff.mpr arr⟩
  have left:=(cont.tendsto (Q t)).comp ((weak t).comp joint)
  have right:=((cont.comp (continuous_roaming_limit weak)).tendsto t).comp arr
  have small:∀ᶠ n in atTop,|F (law (x (j n)))-F (Q (rawNormalized (x (j n))))|<e:=by
    apply (left.sub right).abs.eventually_lt_const
    simpa only [Function.comp_apply,sub_self,abs_zero] using ep
  obtain ⟨n,ok⟩:=small.exists
  exact ok.not_ge (bad (j n))
#print axioms continuous_roaming_limit
#print axioms uniform_roaming_observable
end KiwiLean.R404.Triangular.DiskThreshold

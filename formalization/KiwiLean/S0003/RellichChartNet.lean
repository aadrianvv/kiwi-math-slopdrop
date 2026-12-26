import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-! Compact Euclidean cores have nets of arbitrarily small mesh with a
dimension-only overlap bound. This is the actual geometry behind a finite-rank
Rellich approximation; the number of cells is allowed to grow. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Metric MeasureTheory
open scoped ENNReal NNReal Classical

theorem finite_separated_compact_net {E:Type*} [MetricSpace E] {S:Set E}
    (compact:IsCompact S) {r:ℝ≥0} (rp:0<r):
    ∃A:Finset E, (↑A:Set E)⊆S ∧
      (∀x∈S,∃a∈A,dist x a≤(r:ℝ)) ∧
      (∀a∈A,∀b∈A,a≠b→(r:ℝ)<dist a b):=by
  classical
  obtain ⟨N,_,nf,nc⟩:=Metric.exists_finite_isCover_of_isCompact (ε:=r/2) (by positivity) compact
  have pm:Metric.packingNumber r S<⊤:=by
    have e:2*(r/2)=r:=by exact_mod_cast (show (2:ℝ)*((r:ℝ)/2)=r by ring)
    rw [←e]
    exact (Metric.packingNumber_two_mul_le_externalCoveringNumber _ _).trans_lt
      (nc.externalCoveringNumber_le_encard.trans_lt nf.encard_lt_top)
  let A:=Metric.maximalSeparatedSet r S
  have ac:Metric.IsCover r S A:=Metric.isCover_maximalSeparatedSet pm.ne
  have af:A.Finite:=Set.encard_lt_top_iff.mp ((Metric.encard_maximalSeparatedSet pm.ne).trans_lt pm)
  refine ⟨af.toFinset,by simpa only [Set.Finite.coe_toFinset] using (Metric.maximalSeparatedSet_subset (ε:=r) (A:=S)),?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,da⟩:=ac hx
    change edist x a≤(r:ℝ≥0∞) at da
    rw [edist_nndist,ENNReal.coe_le_coe] at da
    have k:nndist x a≤r:=da
    exact ⟨a,af.mem_toFinset.mpr ha,by exact_mod_cast k⟩
  · intro a ha b hb ab
    have h: (r:ℝ≥0∞)<edist a b:=Metric.isSeparated_maximalSeparatedSet
      (af.mem_toFinset.mp ha) (af.mem_toFinset.mp hb) ab
    rw [edist_nndist,ENNReal.coe_lt_coe] at h
    have k:r<nndist a b:=h
    exact_mod_cast k

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem separated_net_overlap (μ:Measure E) [μ.IsAddHaarMeasure] (A:Finset E)
    {r:ℝ} (rp:0<r) (sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r < dist a b) (x:E):
    (A.filter (fun a=>dist x a≤r)).card ≤ 3^Module.finrank ℝ E:=by
  classical
  let B:=A.filter fun a=>dist x a≤r
  let W:=fun a:E=>closedBall a (r/2)
  have pd:PairwiseDisjoint (↑B:Set E) W:=by
    intro a ha b hb ab
    have ah:=Finset.mem_filter.mp (show a∈A.filter _ from ha)
    have bh:=Finset.mem_filter.mp (show b∈A.filter _ from hb)
    refine Set.disjoint_left.mpr fun y ya yb=>?_
    have le:=dist_triangle_left a b y
    have l:dist y a≤r/2:=ya
    have m:dist y b≤r/2:=yb
    linarith [sep a ah.1 b bh.1 ab]
  have sub:(⋃a∈B,W a)⊆closedBall x (3*(r/2)):=by
    intro y hy
    obtain ⟨a,ha,ay⟩:=Set.mem_iUnion₂.mp hy
    obtain ⟨_,ax⟩:=Finset.mem_filter.mp (show a∈A.filter _ from ha)
    have ay':dist y a≤r/2:=ay
    have d:=dist_triangle y a x
    rw [dist_comm a x] at d
    change dist y x≤3*(r/2)
    linarith
  have h:=measureReal_mono (μ:=μ) sub (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_biUnion_finset pd (fun _ _=>measurableSet_closedBall)
      (fun a _=>(isCompact_closedBall a _).measure_lt_top.ne),
    Measure.addHaar_real_closedBall' μ x (by positivity)] at h
  have each (a:E):μ.real (W a)=(r/2)^Module.finrank ℝ E*μ.real (closedBall 0 1):=
    Measure.addHaar_real_closedBall' μ a (by positivity)
  simp_rw [each] at h
  rw [Finset.sum_const,nsmul_eq_mul,mul_pow] at h
  have cpos:0<(r/2)^Module.finrank ℝ E*μ.real (closedBall (0:E) 1):=by
    have v:=ENNReal.toReal_pos (Metric.measure_closedBall_pos μ (0:E) zero_lt_one).ne'
      (isCompact_closedBall (0:E) 1).measure_lt_top.ne
    change 0<μ.real (closedBall (0:E) 1) at v
    positivity
  have hc:(B.card:ℝ)≤3^Module.finrank ℝ E:=
    le_of_mul_le_mul_right (by simpa only [mul_assoc] using h) cpos
  exact_mod_cast hc

#print axioms finite_separated_compact_net
#print axioms separated_net_overlap
end KiwiLean.S0003

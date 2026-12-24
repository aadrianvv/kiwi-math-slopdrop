import KiwiLean.R007.MarkedPinLimit
import KiwiLean.R007.MovingEventStability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Continuity
/-! Rectangle limits suffice for arbitrary joint endpoint tests only when
the joint rare-event laws, not just their marginals, have suitable
uniform absolute continuity. This theorem carries out that extension. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real Function
open scoped ENNReal Topology symmDiff

private theorem prefix_real_limit {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
    (f:ℕ→Set X):Tendsto (fun n:ℕ=>μ.real (⋃j∈Finset.range (n+1),f j)) atTop (𝓝 (μ.real (⋃j,f j))) := by
  have P: Tendsto (fun n:ℕ=>μ (accumulate f n)) atTop (𝓝 (μ (⋃j,f j))):=tendsto_measure_iUnion_accumulate
  simpa only [measureReal_def,Function.comp_def,accumulate_def,Finset.mem_range,Nat.lt_succ_iff] using
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp P

private theorem finite_rectangle_union_limit {X:Type*} [MeasurableSpace X] (Q:ℝ→Measure X)
    [∀t,IsFiniteMeasure (Q t)] (V W:Measure X) [IsFiniteMeasure V] [IsFiniteMeasure W] {K:ℝ}
    (dom:∀t A,MeasurableSet A→(Q t).real A≤K*sqrt (W.real A)) (f:ℕ→Set X)
    (disj:Pairwise (Disjoint on f)) (mf:∀n,MeasurableSet (f n))
    (lim:∀n,Tendsto (fun t=>(Q t).real (f n)) atTop (𝓝 (V.real (f n)))):
    Tendsto (fun t=>(Q t).real (⋃n,f n)) atTop (𝓝 (V.real (⋃n,f n))) := by
  let U:=⋃n,f n;let C:=fun n:ℕ=>⋃j∈Finset.range (n+1),f j
  have hm:MeasurableSet U:=MeasurableSet.iUnion mf
  have cm(n):MeasurableSet (C n):=MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun _=>mf j
  have sub(n):C n⊆U:=by
    intro x h;obtain ⟨j,hj⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨j,(mem_iUnion.mp hj).choose_spec⟩
  have add(μ:Measure X) [IsFiniteMeasure μ] (n:ℕ):μ.real (C n)=∑j∈Finset.range (n+1),μ.real (f j):=
    measureReal_biUnion_finset (fun _ _ _ _ ne=>disj ne) (fun j _=>mf j)
  have pres(n):Tendsto (fun t=>(Q t).real (C n)) atTop (𝓝 (V.real (C n))):=by
    simp_rw [add];exact tendsto_finsetSum _ (fun j _=>lim j)
  have we:Tendsto (fun n:ℕ=>W.real (U\C n)) atTop (𝓝 0):=by
    simp_rw [measureReal_sdiff (μ:=W) (sub _) (cm _) (measure_ne_top W _)]
    simpa only [C,U,sub_self] using (tendsto_const_nhds (x:=W.real (⋃j,f j))).sub (prefix_real_limit W f)
  let er:=fun n=>K*sqrt (W.real (U\C n))
  have small:Tendsto er atTop (𝓝 0):=by simpa only [er,sqrt_zero,mul_zero] using we.sqrt.const_mul K
  obtain ⟨a,yes,v⟩:=marked_pin_limit (Z:=fun t=>(Q t).real U)
    (B:=fun n t=>(Q t).real (C n)) (b:=fun n=>V.real (C n)) ENNReal.toReal_nonneg small pres
    (by
      intro n;apply Eventually.of_forall;intro t
      refine ⟨measureReal_mono (sub n) (measure_ne_top _ _),?_⟩
      have bound:=dom t (U\C n) (hm.diff (cm n))
      rw [measureReal_sdiff (μ:=Q t) (sub n) (cm n) (measure_ne_top (Q t) _)] at bound
      change _≤_+K*sqrt (W.real (U\C n));linarith only [bound])
  exact (tendsto_nhds_unique v (prefix_real_limit V f)) ▸ yes

theorem joint_cap_setwise {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Q:ℝ→Measure (X×Y)) [∀t,IsFiniteMeasure (Q t)] (V W:Measure (X×Y))
    [IsFiniteMeasure V] [IsFiniteMeasure W] {K:ℝ}
    (dom:∀t E,MeasurableSet E→(Q t).real E≤K*sqrt (W.real E))
    (rect:∀ A:Set X,∀ B:Set Y,MeasurableSet A→MeasurableSet B→
      Tendsto (fun t=>(Q t).real (A×ˢB)) atTop (𝓝 (V.real (A×ˢB)))):
    ∀ E, MeasurableSet E → Tendsto (fun t=>(Q t).real E) atTop (𝓝 (V.real E)) := by
  have all:Tendsto (fun t=>(Q t).real univ) atTop (𝓝 (V.real univ)):=by
    simpa only [univ_prod_univ] using rect univ univ .univ .univ
  refine MeasurableSpace.induction_on_inter (C:=fun E _=>Tendsto (fun t=>(Q t).real E) atTop (𝓝 (V.real E)))
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨a,ha,b,hb,rfl⟩;exact rect a b ha hb
  · intro s hs lim;simp_rw [measureReal_compl hs];exact all.sub lim
  · intro f d mf lim;exact finite_rectangle_union_limit Q V W dom f d mf lim

theorem moving_joint_cap_setwise {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Q:ℝ→Measure (X×Y)) [∀t,IsFiniteMeasure (Q t)] (V W:Measure (X×Y))
    [IsFiniteMeasure V] [IsFiniteMeasure W] {K:ℝ}
    (dom:∀t E,MeasurableSet E→(Q t).real E≤K*sqrt (W.real E))
    (rect:∀ A:Set X,∀ B:Set Y,MeasurableSet A→MeasurableSet B→
      Tendsto (fun t=>(Q t).real (A×ˢB)) atTop (𝓝 (V.real (A×ˢB))))
    {E:ℝ→Set (X×Y)} {A:Set (X×Y)} (mE:∀t,MeasurableSet (E t)) (mA:MeasurableSet A)
    (small:Tendsto (fun t=>W.real (E t ∆ A)) atTop (𝓝 0)):
    Tendsto (fun t=>(Q t).real (E t)) atTop (𝓝 (V.real A)):=
  moving_cap_event_stability mE mA dom small (joint_cap_setwise Q V W dom rect A mA)
#print axioms joint_cap_setwise
#print axioms moving_joint_cap_setwise
end KiwiLean.R007.Gaussian

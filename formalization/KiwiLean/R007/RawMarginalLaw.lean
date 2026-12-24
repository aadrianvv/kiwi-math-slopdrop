import KiwiLean.R007.MovingEventStability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
/-! A coordinatewise limit of raw endpoint masses is a genuine measure,
not merely a finitely additive charge: uniform square-root absolute
continuity controls the tail of every disjoint Borel decomposition. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Function Real
open scoped ENNReal Topology

theorem dominated_raw_limit_measure {X:Type*} [MeasurableSpace X] (Q:ℝ→Measure X)
    [∀t,IsFiniteMeasure (Q t)] (W:Measure X) [IsFiniteMeasure W] {K:ℝ}
    (dom:∀t A,MeasurableSet A→(Q t).real A≤K*sqrt (W.real A)) (c:Set X→ℝ)
    (lim:∀A,MeasurableSet A→Tendsto (fun t=>(Q t).real A) atTop (𝓝 (c A))):
    ∃ V:Measure X,IsFiniteMeasure V ∧ ∀A,MeasurableSet A→V.real A=c A:=by
  have p(A)(ma:MeasurableSet A):0≤c A:=le_of_tendsto (lim A ma) (Eventually.of_forall fun _=>ENNReal.toReal_nonneg)
  have ez:c ∅=0:=tendsto_nhds_unique (lim _ .empty) (by simp)
  let m:=fun A:Set X=>fun _:MeasurableSet A=>ENNReal.ofReal (c A)
  have mz:m ∅ .empty=0:=by dsimp [m];rw [ez,ENNReal.ofReal_zero]
  have count {f:ℕ→Set X} (mf:∀i,MeasurableSet (f i)) (disj:Pairwise (Disjoint on f)):
      m (⋃i,f i) (.iUnion mf)=∑'i,m (f i) (mf i):=by
    let U:=⋃i,f i;let C:=fun n:ℕ=>⋃j∈Finset.range (n+1),f j
    have mU:MeasurableSet U:=.iUnion mf
    have mC(n):MeasurableSet (C n):=.iUnion fun j=>.iUnion fun _=>mf j
    have CU (n):C n⊆U:=by
      intro x hx;obtain ⟨j,hj⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨j,(mem_iUnion.mp hj).choose_spec⟩
    have left(n):c (C n)≤c U:=le_of_tendsto_of_tendsto (lim _ (mC n)) (lim _ mU)
      (Eventually.of_forall fun t=>measureReal_mono (CU n) (measure_ne_top (Q t) _))
    have right(n):c U-c (C n)≤K*sqrt (W.real (U\C n)):=by
      apply le_of_tendsto ((lim _ mU).sub (lim _ (mC n)))
      apply Eventually.of_forall;intro t
      simpa only [measureReal_sdiff (μ:=Q t) (CU n) (mC n) (measure_ne_top (Q t) _)] using dom t (U\C n) (mU.diff (mC n))
    have w0:Tendsto (fun n:ℕ=>W (accumulate f n)) atTop (𝓝 (W U)):=tendsto_measure_iUnion_accumulate
    have w1:Tendsto (fun n:ℕ=>W.real (C n)) atTop (𝓝 (W.real U)):=by
      simpa only [C,U,measureReal_def,Function.comp_def,accumulate_def,Finset.mem_range,Nat.lt_succ_iff] using
        (ENNReal.tendsto_toReal (measure_ne_top W _)).comp w0
    have wt:Tendsto (fun n=>W.real (U\C n)) atTop (𝓝 0):=by
      simp_rw [measureReal_sdiff (μ:=W) (CU _) (mC _) (measure_ne_top W _)];simpa only [sub_self] using (tendsto_const_nhds (x:=W.real U)).sub w1
    have er:Tendsto (fun n=>K*sqrt (W.real (U\C n))) atTop (𝓝 0):=by
      simpa only [sqrt_zero,mul_zero] using wt.sqrt.const_mul K
    have diff:=squeeze_zero (fun n=>sub_nonneg.mpr (left n)) right er
    have ci:Tendsto (fun n=>c (C n)) atTop (𝓝 (c U)):=by
      simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=c U)).sub diff
    have sums(n):c (C n)=∑j∈Finset.range (n+1),c (f j):=by
      apply tendsto_nhds_unique (lim _ (mC n))
      have replace(t:ℝ):(Q t).real (C n)=∑j∈Finset.range (n+1),(Q t).real (f j):=
        measureReal_biUnion_finset (fun _ _ _ _ ne=>disj ne) (fun j _=>mf j)
      simp_rw [replace];exact tendsto_finsetSum _ (fun j _=>lim _ (mf j))
    have hs:HasSum (fun i=>c (f i)) (c U):=(hasSum_iff_tendsto_nat_of_nonneg (fun i=>p _ (mf i)) _).2 <|
      (tendsto_add_atTop_iff_nat 1).1 (ci.congr fun n=>sums n)
    dsimp only [m];rw [←ENNReal.ofReal_tsum_of_nonneg (fun i=>p _ (mf i)) hs.summable,hs.tsum_eq]
  let V:=Measure.ofMeasurable m mz count
  have eval(A)(ma:MeasurableSet A):V A=ENNReal.ofReal (c A):=Measure.ofMeasurable_apply _ ma
  refine ⟨V,⟨by rw [eval _ .univ];exact ENNReal.ofReal_lt_top⟩,?_⟩
  intro A ma;rw [measureReal_def,eval A ma,ENNReal.toReal_ofReal (p A ma)]
#print axioms dominated_raw_limit_measure
end KiwiLean.R007.Gaussian

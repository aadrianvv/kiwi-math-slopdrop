import KiwiLean.R404.RingLocalWeakCriterion
import KiwiLean.R404.RingLocalPaddedGuard
import KiwiLean.R404.RingBoundedGPSFamily
import KiwiLean.R404.SnapshotTests
import KiwiLean.R404.Dec23AnchorMeshDilation
/-! Bounded fixed-time weak convergence ALONE (first sentence of GPS Theorem 9.5)
suffices. No assumed convergence of any individual crossing probability,
no full-plane metric, no consistency among the separate limiting laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Set Filter MeasureTheory TopologicalSpace GPSMarks GPSPlane GPSBoundary GPSQuad Snapshot
open scoped ENNReal Topology
theorem native_law_from_local_weak (q:ℕ→GPSMarks.Bias)(published:LocalWeak q):
    ∃v:ProbabilityMeasure GPSPlane.State,Tendsto (natBiasLaw q) atTop (𝓝 v):=by
 classical
 apply weak_of_tests
 intro S t u tp tu u1
 obtain ⟨k,kp,inside⟩:=finite_room (pad t) S
 let m:=3*k
 have mp:0<m:=Nat.mul_pos (by decide) kp
 have eq:(m:ℝ)/3=k:=by dsimp only [m]; push_cast; ring
 have hp(j:S):range (embeddedTest (pad t j.val)).val ⊆ Metric.ball 0 ((m:ℝ)/3):=eq.symm ▸ inside j.val j.property
 have hw(j:S):range (embeddedTest (pad t j.val)).val ⊆ Metric.ball 0 (m:ℝ):=
   (hp j).trans (Metric.ball_subset_ball (by have:=Nat.cast_nonneg (α:=ℝ) m; linarith))
 let E(j:S):=bit (⟨fromChart (pad t j.val),hw j⟩:DTest m)
 let H(j:S):=guardedHit m (pad u j.val)
 let A:Set (Room m):=⋂j:S,E j
 let O:Set (Room m):=⋂j:S,H j
 have ca:IsClosed A:=isClosed_iInter (fun j=>bit_closed (⟨fromChart (pad t j.val),hw j⟩:DTest m))
 have op:IsOpen O:=isOpen_iInter_of_finite (fun j=>guardedHit_open m _)
 have ao:A⊆O:=fun _ h=>mem_iInter.mpr fun j=>hard_implies_guard
   (easier j.val (by exact_mod_cast tp) (by exact_mod_cast tu) (by exact_mod_cast u1)) (hw j) (mem_iInter.mp h j)
 have eqh(n:ℕ):(natBiasLaw q n:Measure State) (allTests S t)=(croppedLaw q m n:Measure (Room m)) A:=by
   change ((siteLaw (q n)).map (encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n))) (allTests S t) =
       ((siteLaw (q n)).map (recorded m n)) A
   rw [Measure.map_apply (continuous_encode _ _).measurable (closed S t).measurableSet,
       Measure.map_apply (recorded_meas _ _) ca.measurableSet]
   congr 1
   ext w
   change (∀i∈S,pad t i∈(encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n) w).crossed) ↔ _
   exact ⟨fun h=>mem_iInter.mpr fun j=>(inner_test_matches _ (hp j) w).mpr (h j.val j.property),
      fun h i hi=>(inner_test_matches _ (hp ⟨i,hi⟩) w).mp (mem_iInter.mp h ⟨i,hi⟩)⟩
 have eh(n:ℕ):(croppedLaw q m n:Measure (Room m)) O ≤ (natBiasLaw q n:Measure State) (allTests S u):=by
   change ((siteLaw (q n)).map (recorded m n)) O ≤
     ((siteLaw (q n)).map (encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n))) (allTests S u)
   rw [Measure.map_apply (recorded_meas _ _) op.measurableSet,
     Measure.map_apply (continuous_encode _ _).measurable (closed S u).measurableSet]
   apply measure_mono
   intro w h i hi
   exact guard_implies_full (mem_iInter.mp h (⟨i,hi⟩:S))
 obtain ⟨metr,ν,weak⟩:=published m mp
 let :PseudoMetrizableSpace (Room m):=metr
 change limsup (fun n=>(natBiasLaw q n:Measure State) (allTests S t)) atTop ≤
     liminf (fun n=>(natBiasLaw q n:Measure State) (allTests S u)) atTop
 rw [show (fun n=>(natBiasLaw q n:Measure State) (allTests S t)) =
      (fun n=>(croppedLaw q m n:Measure (Room m)) A) from funext eqh]
 exact (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak ca).trans
   ((measure_mono ao).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak op).trans
     (liminf_le_liminf (Eventually.of_forall eh))))
#print axioms native_law_from_local_weak
end KiwiLean.R404.Triangular.GPSRoom

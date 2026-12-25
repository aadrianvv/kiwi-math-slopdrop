import KiwiLean.R404.RingCroppedRoom
import KiwiLean.R404.RingBoundedGPSFamily
import KiwiLean.R404.RingClosedJointPrices
import KiwiLean.R404.Dec23AnchorMeshDilation
/-! Localization of the single fixed signed weak state law. There need not
be a single infinite-volume source measure or consistent restrictions.
For each finite observable choose one bounded room; its closed-test upper
bound and individual crossing prices determine all the needed joint prices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Set Filter MeasureTheory TopologicalSpace GPSMarks GPSPlane GPSBoundary GPSQuad
open scoped ENNReal Topology
def LocalSlices (q:ℕ→Bias):Prop:=∀m:ℕ,0<m→∃ν:ProbabilityMeasure (Room m),
 ClosedJoint.Upper atTop (croppedLaw q m) ν ∧
 ∀F:DTest m, ClosedJoint.Price atTop (croppedLaw q m) ν (bit F)
theorem native_law_from_local_slices (q:ℕ→Bias)(printed:LocalSlices q):
    ∃v:ProbabilityMeasure GPSPlane.State,Tendsto (natBiasLaw q) atTop (𝓝 v):=by
 classical
 let : SecondCountableTopology GPSPlane.State := (quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
 have :Countable testFamily:=testFamily_countable.to_subtype
 apply GPSCutoff.weak_law_of_finite_patterns _ _ (read (d:=testFamily)) measurable_read (finite_controls testFamily_dense)
 apply GPSCutoff.positive_to_patterns _ _ _ measurable_read
 intro S
 obtain ⟨k,kp,inside⟩:=finite_room (fun j:testFamily=>j.val) S
 let m:=3*k
 have mp:0<m:=Nat.mul_pos (by decide) kp
 have eq:(m:ℝ)/3=k:=by dsimp only [m]; push_cast; ring
 have hp(j:S):range (embeddedTest j.val.val).val ⊆ Metric.ball 0 ((m:ℝ)/3):=eq.symm ▸ inside j.val j.property
 have hw(j:S):range (embeddedTest j.val.val).val ⊆Metric.ball 0 (m:ℝ):=
   (hp j).trans (Metric.ball_subset_ball (by have:=Nat.cast_nonneg (α:=ℝ) m; linarith))
 let E(j:S):=bit (⟨fromChart j.val.val,hw j⟩:DTest m)
 obtain ⟨ν,upper,individual⟩:=printed m mp
 let A:Set (Room m):={x|∀j:S,x∈E j}
 let B:Set GPSPlane.State:={x|∀i∈S,read i x=true}
 have ca:IsClosed A:=by
   have e:A=⋂j:S,E j:=by ext; simp [A]
   rw [e];exact isClosed_iInter (fun j=>bit_closed (⟨fromChart j.val.val,hw j⟩:DTest m))
 have mb:MeasurableSet B:=by
   have e:B=⋂j:S,(read j.val) ⁻¹' ({true}:Set Bool):=by ext; simp [B]
   rw [e];exact MeasurableSet.iInter (fun j=>measurable_read j.val (measurableSet_singleton true))
 have all:ClosedJoint.Price atTop (croppedLaw q m) ν A:=by
   simpa [A,ClosedJoint.allIn] using upper.finite_prices E
     (fun j=>bit_closed (⟨fromChart j.val.val,hw j⟩:DTest m)) (fun j=>individual (⟨fromChart j.val.val,hw j⟩:DTest m)) Finset.univ
 refine ⟨(ν:Measure (Room m)).real A,all.congr ?_⟩
 intro n
 change (((siteLaw (q n)).map (recorded m n)) A).toReal = (((siteLaw (q n)).map (encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n))) B).toReal
 rw [Measure.map_apply (recorded_meas _ _) ca.measurableSet, Measure.map_apply (continuous_encode _ _).measurable mb]
 congr 2
 ext w
 change (∀j:S,recorded m n w∈E j) ↔ ∀i∈S,read i (encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n) w)=true
 exact ⟨fun h i hi=>decide_eq_true ((inner_test_matches i.val (hp ⟨i,hi⟩) w).mp (h ⟨i,hi⟩)),
   fun h j=>(inner_test_matches j.val.val (hp j) w).mpr (of_decide_eq_true (h j.val j.property))⟩
#print axioms native_law_from_local_slices
end KiwiLean.R404.Triangular.GPSRoom

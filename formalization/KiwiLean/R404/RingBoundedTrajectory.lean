import KiwiLean.R404.RingCroppedRoom
import KiwiLean.R404.RingGPSFixedSquareBias
import KiwiLean.R404.RingFiniteJ1Endpoint
import KiwiLean.R404.Dec23GPSCadlagMarks
/-! The bounded near-critical site-label process on its original finite time range,
before invoking the weak convergence part of GPS Theorem 9.4. No whole-plane or
off-interval coordinates are stored. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Filter Set MeasureTheory TopologicalSpace GPSMarks GPSClockDistance GPSFixedSnapshot DiskThreshold
open scoped Topology ENNReal
abbrev Time:=Window 1
def clipTime (t:ℝ):Time:=⟨max (-1) (min t 1),le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
def Trajectory (m:ℕ):= {f:Time→Room m // IsCadlag f}
instance (m:ℕ):MeasurableSpace (Trajectory m):=MeasurableSpace.comap (fun x:Trajectory m=>x.val) inferInstance
def run {m:ℕ}(x:Trajectory m)(t:ℝ):Room m:=x.val (clipTime t)
theorem measurable_run (m:ℕ)(t:ℝ):Measurable (fun x:Trajectory m=>run x t):=
 (measurable_pi_apply _).comp measurable_subtype_coe
private theorem clock_nonneg (n:ℕ):0≤snapshotRate fixedSquareArm n:=
 div_nonneg (Real.rpow_nonneg (meshRadius_pos n).le _) (fixedSquareArm_nonneg n)
theorem rate_minus_one (n:ℕ):biasAt (snapshotRate fixedSquareArm n) (clock_nonneg n) (-1)=fixedSquareBias n:=by
 apply Subtype.ext
 simp [biasAt,rawBias,fixedSquareBias,minusOneBias]
theorem restricted_cadlag {Z:Type*} [TopologicalSpace Z]{f:ℝ→Z}(h:IsCadlag f):
    IsCadlag (fun t:Time=>f t.val):=by
 constructor
 · intro t
   apply (h.1 t.val).tendsto.comp
   exact tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousWithinAt.tendsto,self_mem_nhdsWithin⟩
 · intro t
   obtain ⟨z,ht⟩:=h.2 t.val
   refine ⟨z,ht.comp ?_⟩
   exact tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousWithinAt.tendsto,self_mem_nhdsWithin⟩
def boundedSample (m n:ℕ)(w:Marks):Trajectory m :=
  ⟨fun s=>recorded m n (process (snapshotRate fixedSquareArm n) (clock_nonneg n) w s.val),
    restricted_cadlag ((process_isCadlag _ _ w).continuous_comp
    ((toRoom m).continuous.comp ((roomRead_continuous m n).comp (clip_continuous m n))))⟩
theorem boundedSample_measurable (m n:ℕ):Measurable (boundedSample m n):=
 (Measurable.of_eval (fun s:Time=>(recorded_meas m n).comp (measurePreserving_configuration
    (biasAt (snapshotRate fixedSquareArm n) (clock_nonneg n) s.val)).measurable)).subtype_mk
def boundedProcessLaw (m n:ℕ):ProbabilityMeasure (Trajectory m):=
  ProbabilityMeasure.map (⟨markLaw,inferInstance⟩:ProbabilityMeasure Marks) (boundedSample m n)
theorem initial_law (m n:ℕ):(boundedProcessLaw m n).map (fun x=>run x (-1))=croppedLaw fixedSquareBias m n:=by
 apply Subtype.ext
 change (markLaw.map (boundedSample m n)).map (fun x=>run x (-1))=(siteLaw (fixedSquareBias n)).map (recorded m n)
 rw [Measure.map_map (measurable_run m _) (boundedSample_measurable m n)]
 have e:(fun x=>run x (-1)) ∘ boundedSample m n = recorded m n ∘ configuration (fixedSquareBias n):=by
   funext w
   change recorded m n (configuration (biasAt _ _ (clipTime (-1)).val) w)=_
   have c:(clipTime (-1)).val=(-1:ℝ):=by norm_num [clipTime]
   rw [c,rate_minus_one]
   rfl
 rw [e,←Measure.map_map (recorded_meas m n) (measurePreserving_configuration _).measurable,
     (measurePreserving_configuration _).map_eq]
#print axioms initial_law
end KiwiLean.R404.Triangular.GPSRoom

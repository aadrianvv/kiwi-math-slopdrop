import KiwiLean.R404.RingRoughRationalPorts

/-! One rational crossing test is simultaneously an upper bound
at a magnified mesh and a lower bound, up to a terminal error, at
the original mesh. This comparison uses the unconditioned field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def openPath (d p q : Tile) (b : Bool) : Signal := fun n =>
  {u | across ((d n).sites ∩ {z | u z = b}) (p n).sites (q n).sites}

def signed (E : Signal) (b : Bool) : Signal :=
  if b then E else fun n => (E n)ᶜ

theorem path_vote (d p q : Tile) (b : Bool) :
    (testBox d b).vote p q = signed (openPath d p q b) b := by
  have eq : (testBox d b).part p q = openPath d p q b := by
    funext n
    simp only [Probe.part,Probe.test,testBox,zero_shift,sites_single,preimage_id,openPath]
    rfl
  unfold Probe.vote
  rw [eq]
  rfl

theorem path_ms (d p q : Tile) (b : Bool) (n : ℕ) : MeasurableSet (openPath d p q b n) := by
  apply path_measurable
  intro x
  by_cases h : x ∈ (d n).sites
  · simp only [Set.mem_ofPred_eq,mem_inter_iff,h,true_and]
    exact (measurableSet_singleton b).preimage (measurable_pi_apply _)
  simp [h]

variable {d p q D P Q : Tile} {s : ℝ} {c : ℝ × ℝ} {m n : ℕ}

theorem translate_test (b : Bool)
    (dom : (d n).sites ⊆ (enlarged c s D n).sites)
    (left : (p n).sites ⊆ (enlarged c s P n).sites)
    (right : (q n).sites ⊆ (enlarged c s Q n).sites) :
    openPath d p q b n ⊆ shiftConfig (displacement c s n) ⁻¹' openPath D P Q b (magnify s n) := by
  rintro u ⟨x,hx,y,hy,walk⟩
  refine ⟨_,mem_enlarged (left hx),_,mem_enlarged (right hy),walk.add_left _ ?_⟩
  rintro z ⟨hz,col⟩
  exact ⟨mem_enlarged (dom hz),by simpa only [shiftConfig,Set.mem_ofPred_eq,add_neg_cancel_left] using col⟩

theorem missed_test (b : Bool) (dom : (D n).sites ⊆ (d n).sites)
    (left : (P n).sites ⊆ ((p n).grow (cellsAt (meshRadius n) (1/(m:ℝ)))).sites)
    (right : (Q n).sites ⊆ ((q n).grow (cellsAt (meshRadius n) (1/(m:ℝ)))).sites) :
    openPath D P Q b n \ openPath d p q b n ⊆ trouble d p q m n := by
  rintro u ⟨⟨x,hx,y,hy,walk⟩,no⟩
  refine ⟨b,fun h => no (h.mp ⟨x,left hx,y,right hy,?_⟩)⟩
  apply walk.mono
  exact fun _ hz => ⟨dom hz.1,hz.2⟩

structure RationalTest where
  domain : RationalWindow
  src : RationalWindow
  dst : RationalWindow
  color : Bool
  deriving Countable

def RationalTest.path (A : RationalTest) :=
  openPath A.domain.tile A.src.tile A.dst.tile A.color

def RationalTest.vote (A : RationalTest) := signed A.path A.color

theorem RationalTest.measurable (A : RationalTest) (n : ℕ) : MeasurableSet (A.path n) :=
  path_ms ..

#print axioms translate_test
#print axioms missed_test
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

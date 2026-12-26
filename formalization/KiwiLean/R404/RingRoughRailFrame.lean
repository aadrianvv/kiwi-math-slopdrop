import KiwiLean.R404.RingRoughRailPlan
import KiwiLean.R404.Dec25CorridorCofinalCut
import KiwiLean.R404.Dec25CorridorRecursiveCut

/-! Apply the physical seam estimate to the actual catalog. The
cardinality bound, the rail placements, and the geometric hypotheses
of the four-arm comparison all follow from the window and separation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {A : Banks} {w : Seam.Window} {p q : Tile}

def Plan.labels (D : Plan A w p q) (m : ℕ) := D.count*m^9
def railRadius (m n : ℕ) := cellsAt (meshRadius n) (1/(m:ℝ)^9)
def railWidth (m n : ℕ) := cellsAt (meshRadius n) (1/(m:ℝ))+1

def borders (A : Banks) (w : Seam.Window) (p q : Tile) := marks (catalog (kit A w p q))

def Plan.bankBits (D : Plan A w p q) (b : Bool) (m n : ℕ) (u : Config) :=
  physicalBits (baseLine D.l n) (baseLine D.u n) (baseLine D.y n) (railRadius m n)
    (D.labels m) (railWidth m n) (borders A w p q n) (slab A w n) (p n).sites (q n).sites b u

theorem Plan.frames (D : Plan A w p q) (a : RatedSet A) (b : Rated p) (c : Rated q)
    (far : Remote p q) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      let T := borders A w p q n
      CutFrame (baseLine D.l n) (baseLine D.u n) (baseLine D.y n) (railRadius m n)
        (cellsAt (meshRadius n) (1/(m:ℝ))) (cellsAt (meshRadius n) B) (D.labels m)
        T T (slab A w n) (p n).sites (q n).sites := by
  obtain ⟨e,ep,gap⟩ := far
  let I := catalog (kit A w p q)
  have away (i : I) := D.clear (grade i.val) (Finset.mem_image_of_mem grade i.property)
  have span : w.t+1 < D.y+1-1+D.count := by simpa only [add_sub_cancel_right] using D.high
  refine ⟨e/3,by positivity,?_⟩
  have work := cofinal_cut_frames meshRadius mesh_pos mesh_big (slab A w)
    (fun n => (p n).sites) (fun n => (q n).sites)
    (fun n (i : I) => i.val n) (fun i => grade i.val)
    (borders A w p q) (kit_rated a w b c).known D.nonzero
    (show 0 < e/3 by positivity) D.count span (fun i => (away i).1) (fun i => (away i).2)
    (Eventually.of_forall (kit_fixed A w p q))
  have sub : ∀ᶠ n in atTop, ∀ z ∈ slab A w n, D.y+1 ≤ (z.2:ℝ)/meshRadius n ∧
      (z.2:ℝ)/meshRadius n ≤ w.t+1 := by
    filter_upwards [slab_bounds A w] with n ok z hz
    exact ⟨D.low.trans (ok z hz).1,(ok z hz).2⟩
  have eq (n) : ⌊(D.y+1-1)*meshRadius n⌋ = baseLine D.y n := by simp [baseLine]
  have sep : ∀ᶠ n in atTop, ∀ x ∈ (p n).sites, ∀ y ∈ (q n).sites,
      2*(e/3) < (latticeDist x y:ℝ)/meshRadius n := by
    filter_upwards [gap] with n good x hx y hy
    exact lt_of_lt_of_le (by linarith : 2*(e/3) < e) ((le_div_iff₀ (mesh_pos n)).mpr
      (good x hx y hy))
  simpa only [eq,borders,marks,I,baseLine,railRadius,Plan.labels] using work sub sep

def passage (A : Banks) (w : Seam.Window) (p q : Tile) (b : Bool) : Signal := fun n =>
  {u | across (slab A w n ∩ openSites (sameColour b u)) (p n).sites (q n).sites}

theorem Plan.read (D : Plan A w p q) (charts : DomainCharts) (a : RatedSet A)
    (b : Rated p) (c : Rated q) (far : Remote p q)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical)) (col : Bool)
    (child : ∀ᶠ m in atTop, ∀ j, eventCauchy μ (fun n => {x | D.bankBits col m n (G n x) j})) :
    eventCauchy μ (fun n => G n ⁻¹' passage A w p q col n) := by
  obtain ⟨d,dp,order⟩ := PivotalAngle.disk_order charts
  obtain ⟨K,kp,pay⟩ := Shore.balanced_four dp order
  obtain ⟨B,bp,frame⟩ := D.frames a b c far
  let Y := (catalog (kit A w p q)).card
  have edges (n) : (borders A w p q n).card ≤ Y := by
    exact Finset.card_image_le.trans (by simp [Y])
  exact crossing_cauchy_from_children (zero_le_one.trans kp) pay G law meshRadius mesh_pos
    mesh_big (slab A w) (fun n => (p n).sites) (fun n => (q n).sites) col D.count Y bp
    (fun _ => baseLine D.l) (fun _ => baseLine D.u) (fun _ => baseLine D.y)
    (fun _ => borders A w p q) (fun _ => borders A w p q)
    (Eventually.of_forall fun _ => Eventually.of_forall edges) frame child

#print axioms Plan.frames
#print axioms Plan.read
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

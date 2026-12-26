import KiwiLean.R404.RingRoughRailActive

/-! Only the slots that are active on a whole tail require a child
reading. Each child has the original color, a genuinely smaller
window, and a single rectangular terminal at either end. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Plan
variable {A : Banks} {w : Seam.Window} {p q : Tile} (D : Plan A w p q) {m : ℕ}

def patch (m : ℕ) (j : D.Label m) : Tile := fun n => Rect.box (D.pt m n j) (railRadius m n)

def source (m : ℕ) : Slot (D.Label m) → Tile
  | .inl _ => p
  | .inr (.inl _) => p
  | .inr (.inr (.inl i)) => D.patch m i
  | .inr (.inr (.inr (i,_))) => D.patch m i

def sink (m : ℕ) : Slot (D.Label m) → Tile
  | .inl _ => q
  | .inr (.inl i) => D.patch m i
  | .inr (.inr (.inl _)) => q
  | .inr (.inr (.inr (_,j))) => D.patch m j

def child (m : ℕ) (j : Slot (D.Label m)) :=
  w.cut true (childSide (fun k : D.Label m => k.1) j) D.l D.u

def passes (m : ℕ) (j : Slot (D.Label m)) :=
  ∀ᶠ n in atTop, usedSlot (D.enable m n) (fun k => k.1) j

theorem descend (j : Slot (D.Label m)) : rank A (D.child m j) < rank A w := D.drop _

theorem pruned {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → Ω → Config} (a : RatedSet (kit A w p q)) (col : Bool) (m : ℕ)
    (work : ∀ j, D.passes m j → eventCauchy μ (fun n =>
      G n ⁻¹' passage A (D.child m j) (D.source m j) (D.sink m j) col n)) :
    ∀ j, eventCauchy μ (fun n => {x | D.bankBits col m n (G n x) j}) := by
  obtain ⟨B,stable⟩ := D.fixed_labels a m
  let V := fun n (j : D.Label m) => boxAround (D.pt m n j) (railRadius m n)
  let W := fun n (x : Ω) v => (slab A w n ∩ openSites (sameColour col (G n x))) ∩
    room (baseLine D.l n) (baseLine D.u n) v
  apply cauchy_used_children μ W (fun n => (p n).sites) (fun n => (q n).sites)
    V (fun j => j.1) (D.enable m) B stable
  intro j hj
  have good : D.passes m j := by
    filter_upwards [stable] with n eq
    rw [show D.enable m n = B by ext i;exact eq i]
    exact hj
  apply eventCauchy_congr _ (work j good)
  refine Eventually.of_forall fun n => ?_
  have left : childLeft (p n).sites (V n) j = (D.source m j n).sites := by
    rcases j with b|i|i|⟨i,k⟩ <;> simp only [childLeft,V,source,patch,Rect.box_sites]
  have right : childRight (q n).sites (V n) j = (D.sink m j n).sites := by
    rcases j with b|i|i|⟨i,k⟩ <;> simp only [childRight,V,sink,patch,Rect.box_sites]
  ext x
  simp only [left,right,passage,mem_preimage,mem_ofPred_eq,W,child,
    slab_cut A w D.l D.u D.left D.right]
  rw [inter_right_comm (slab A w n) (openSites _)]

theorem combine (charts : DomainCharts) (a : RatedSet A)
    (b : Rated p) (c : Rated q) (far : Remote p q)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical)) (col : Bool)
    (work : ∀ᶠ m in atTop, ∀ j, D.passes m j → eventCauchy μ (fun n =>
      G n ⁻¹' passage A (D.child m j) (D.source m j) (D.sink m j) col n)) :
    eventCauchy μ (fun n => G n ⁻¹' passage A w p q col n) :=
  D.read charts a b c far law col
    (work.mono fun m good => D.pruned (G:=G) (kit_rated a w b c) col m good)

#print axioms combine
end Banks.Plan
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

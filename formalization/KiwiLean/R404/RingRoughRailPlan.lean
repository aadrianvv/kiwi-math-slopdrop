import KiwiLean.R404.RingRoughRailWindow

/-! Choose the row origin away from all rational translates of the
existing physical levels. All later gate activations and offsets are
therefore tested with strict limiting inequalities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Simple (A : Banks) (w : Seam.Window) :=
  (levels (grades A) w.l w.r).card ≤ 1 ∧ (levels (grades A) w.b w.t).card ≤ 1

structure Plan (A : Banks) (w : Seam.Window) (p q : Tile) where
  l : ℝ
  u : ℝ
  y : ℝ
  count : ℕ
  left : w.l < l
  nonzero : l < u
  right : u < w.r
  low : y+1 ≤ w.b-1
  high : w.t+1 < y+count
  clear : ∀ x ∈ grades (kit A w p q), l ≠ x ∧ u ≠ x
  off : ∀ x ∈ grades (kit A w p q), ∀ d : ℚ, y+d ≠ x
  drop : ∀ side, rank A (w.cut true side l u) < rank A w

theorem origin (X : Finset ℝ) (b : ℝ) :
    ∃ y : ℝ, y+1 ≤ b-1 ∧ ∀ x ∈ X, ∀ d : ℚ, y+d ≠ x := by
  let Z := range (fun t : X × ℚ => t.1.val - t.2)
  have sm : Z.Countable := countable_range _
  obtain ⟨y,away,near⟩ := (sm.dense_compl ℝ).exists_mem_open isOpen_Iio (show (Iio (b-2)).Nonempty from nonempty_Iio)
  refine ⟨y,by linarith only [show y < b-2 from near],?_⟩
  intro x hx d eq
  apply away
  exact ⟨(⟨x,hx⟩,d),by dsimp only;linarith⟩

theorem plan_of_rails {A : Banks} {w : Seam.Window} {p q : Tile} {l u : ℝ}
    (left : w.l < l) (lu : l < u) (right : u < w.r)
    (clear : ∀ x ∈ grades (kit A w p q), l ≠ x ∧ u ≠ x)
    (drop : ∀ side, rank A (w.cut true side l u) < rank A w) :
    Nonempty (Plan A w p q) := by
  obtain ⟨y,low,off⟩ := origin (grades (kit A w p q)) w.b
  obtain ⟨C,h⟩ := exists_nat_gt (w.t+1-y)
  exact ⟨⟨l,u,y,C,left,lu,right,low,by linarith,clear,off,drop⟩⟩

def flipped (d : Tile) : Tile := fun n => ⟨(d n).ylo,(d n).yhi,(d n).xlo,(d n).xhi⟩

def exchange (A : Banks) := A.image flipped

def reversed (w : Seam.Window) : Seam.Window := ⟨w.b,w.t,w.l,w.r⟩

theorem flipped_margins (d : Tile) : margins (flipped d) = margins d := by
  ext
  simp only [margins,flipped,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem exchange_catalog (A : Banks) : catalog (exchange A) = catalog A := by
  ext f
  simp only [catalog,exchange,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨d,h,rfl⟩,m⟩
    exact ⟨d,h,(flipped_margins d) ▸ m⟩
  rintro ⟨d,h,m⟩
  exact ⟨_,⟨d,h,rfl⟩,by rw [flipped_margins];exact m⟩

theorem exchange_rank (A : Banks) (w : Seam.Window) :
    rank (exchange A) (reversed w) = rank A w := by
  simp only [rank,grades,exchange_catalog,Seam.Window.complexity,reversed,add_comm]

theorem exchange_kit (A : Banks) (w : Seam.Window) (p q : Tile) :
    grades (kit (exchange A) (reversed w) (flipped p) (flipped q)) = grades (kit A w p q) := by
  have eq : kit (exchange A) (reversed w) (flipped p) (flipped q) = exchange (kit A w p q) := by
    simp only [kit,exchange,Finset.image_insert]
    rfl
  rw [eq,grades,exchange_catalog];rfl

theorem plan_or_simple (A : Banks) (w : Seam.Window) (p q : Tile) :
    Simple A w ∨ Nonempty (Plan A w p q) ∨
      Nonempty (Plan (exchange A) (reversed w) (flipped p) (flipped q)) := by
  let G := grades (kit A w p q)
  rcases split_window w (grades A) (grades A) G G (↑G) G.finite_toSet.countable with
    ok|⟨v,l,u,d,left,lu,right,lo,hi,_,_,_,drop⟩
  · exact .inl ok
  have good : ∀ x ∈ G, l ≠ x ∧ u ≠ x :=
    fun x hx => ⟨fun h => lo (h.symm ▸ hx), fun h => hi (h.symm ▸ hx)⟩
  cases v
  · right;right
    apply plan_of_rails (l:=l) (u:=u) left lu right
    · rw [exchange_kit];exact good
    intro side
    rw [show (reversed w).cut true side l u = reversed (w.cut false side l u) from
      by cases side <;> rfl,exchange_rank,exchange_rank]
    exact drop side
  exact .inr (.inl (plan_of_rails left lu right good drop))

#print axioms plan_or_simple
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

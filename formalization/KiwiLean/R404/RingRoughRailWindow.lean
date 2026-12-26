import KiwiLean.R404.RingRoughRailLevels
import KiwiLean.R404.Dec25CorridorSeamTree

/-! A moving window is rounded with closed sides. Arbitrarily many
terminals or newly introduced windows enlarge the finite list of
forbidden levels, without increasing the old-wall rank. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def baseLine (a : ℝ) : Level := fun n => ⌊a*meshRadius n⌋

def drawn (w : Seam.Window) : Tile := fun n =>
  ⟨baseLine w.l n,baseLine w.r n,baseLine w.b n,baseLine w.t n⟩

def slab (A : Banks) (w : Seam.Window) (n : ℕ) := sites A n ∩ (drawn w n).sites

def kit (A : Banks) (w : Seam.Window) (p q : Tile) := insert p (insert q (insert (drawn w) A))

def rank (A : Banks) (w : Seam.Window) := w.complexity (grades A) (grades A)

theorem drawn_rated (w : Seam.Window) : Rated (drawn w) := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨⟨w.l,(Slope.floor w.l).add (-1)⟩,⟨w.r,Slope.floor w.r⟩,
    ⟨w.b,(Slope.floor w.b).add (-1)⟩,⟨w.t,Slope.floor w.t⟩⟩

theorem kit_rated {A : Banks} (a : RatedSet A) (w : Seam.Window) {p q : Tile}
    (b : Rated p) (c : Rated q) : RatedSet (kit A w p q) :=
  ((a.insert (drawn_rated w)).insert c).insert b

theorem kit_fixed (A : Banks) (w : Seam.Window) (p q : Tile) (n : ℕ) :
    let E := marks (catalog (kit A w p q)) n
    FixedBy E E (slab A w n) ∧ FixedBy E E (p n).sites ∧ FixedBy E E (q n).sites := by
  have sub : A ⊆ kit A w p q := fun _ h => by simp [kit,h]
  exact ⟨(fixed_sites sub n).inter (fixed_margin (by simp [kit]) n),
    fixed_margin (by simp [kit]) n,fixed_margin (by simp [kit]) n⟩

theorem box_cut (w : Seam.Window) (l u : ℝ) (left : w.l < l) (right : u < w.r)
    (n : ℕ) (side : Bool) :
    (drawn (w.cut true side l u) n).sites =
      (drawn w n).sites ∩ room (baseLine l n) (baseLine u n) side := by
  have rising {x y : ℝ} (h : x < y) : baseLine x n ≤ baseLine y n :=
    Int.floor_mono (mul_le_mul_of_nonneg_right h.le (mesh_pos n).le)
  have := rising left
  have := rising right
  ext z
  cases side <;> simp only [Seam.Window.cut,drawn,Rect.sites,Set.mem_inter_iff,mem_ofPred_eq,
    room,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem slab_cut (A : Banks) (w : Seam.Window) (l u : ℝ) (left : w.l < l) (right : u < w.r)
    (n : ℕ) (side : Bool) :
    slab A (w.cut true side l u) n =
      slab A w n ∩ room (baseLine l n) (baseLine u n) side := by
  rw [slab,box_cut w l u left right,← inter_assoc,slab]

theorem slab_bounds (A : Banks) (w : Seam.Window) :
    ∀ᶠ n in atTop, ∀ z ∈ slab A w n,
      w.b-1 ≤ (z.2:ℝ)/meshRadius n ∧ (z.2:ℝ)/meshRadius n ≤ w.t+1 := by
  have lo : Slope (baseLine w.b) w.b := Slope.floor w.b
  have hi : Slope (baseLine w.t) w.t := Slope.floor w.t
  unfold Slope at *
  filter_upwards [lo.eventually_const_lt (show w.b-1 < w.b by linarith),
    hi.eventually_lt_const (show w.t < w.t+1 by linarith)] with n a b z hz
  have lower : baseLine w.b n ≤ z.2 := hz.2.2.2.1
  have upper : z.2 ≤ baseLine w.t n := hz.2.2.2.2
  exact ⟨a.le.trans ((div_le_div_iff_of_pos_right (mesh_pos n)).mpr (by exact_mod_cast lower)),
    ((div_le_div_iff_of_pos_right (mesh_pos n)).mpr (by exact_mod_cast upper)).trans b.le⟩

#print axioms kit_fixed
#print axioms slab_cut
#print axioms slab_bounds
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

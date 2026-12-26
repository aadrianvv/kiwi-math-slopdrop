import KiwiLean.R404.RingRoughPaintTouch

/-! The entire deterministic preparation for one raster observation.
The ordinary pair uses the large-overlap lemma and all pairs ending
at a shoulder use pruning instead. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {γ δ : ℝ} {k : ℕ} {B : Finset Site} {y : Tuple k} {T : PixelTest}
  {F : Finset Pixel} {A C E : Banks} {L : Lines}

theorem Stamped.sub (h : Stamped L A) (s : C ⊆ A) : Stamped L C :=
  fun d hd => h d (s hd)

def Different (A C : Banks) := ∀ x ∈ grades A, x ∉ grades C

theorem plain_rich {H : Probe} {D : Banks} (s : Stamped L H.D)
    (dom : H.D = remove (remove D A) C) (sub : D ⊆ E) (p : H.P ⊆ E) (q : H.Q ⊆ E)
    (t : RatedSet E) (a : RatedSet A) (c : RatedSet C)
    (m : Different A E) (u : Different C E)
    (wide : ∀ K M, ∀ᶠ n in atTop, WideWith K M n E E) : Rich H := by
  intro K near M
  filter_upwards [near,s.large M,wide K M,clear_of a t m K M,clear_of c t u K M]
    with n le large big outer inner
  apply wide_common p q le large _ big
  rw [dom]
  have first : WideWith K M n D E := fun d hd => big d (sub hd)
  exact (first.remove outer).remove inner

def wallSet (γ : ℝ) (B : Finset Site) (F : Finset Pixel) : Set ℝ :=
  (grades (pixels F) : Set ℝ) ∪ (grades (cells (thickness γ) B) : Set ℝ)

theorem raster_ready (gp : 0 < γ) (dp : 0 < δ) (clear : rasterClear γ (2*δ) B y T)
    (a : avoids F ratios) (sep : (cellSystem gp).Away (pixels F))
    (ne : FacesApart γ δ (coords y)) (off : FacesAvoid γ δ (coords y) (wallSet γ B F))
    (dom : T.domain ⊆ F) (left : T.left ⊆ F) (right : T.right ⊆ F)
    (pair : Bank k × Bank k) (valid : rootQuery (rasterInc γ B y T) pair.1 pair.2) :
    Ready (raster γ δ B y T pair) := by
  let L := (cellSystem gp).extend baseLines
  have t := (cellSystem gp).promote sep a.stamped
  have m := (cell_lines gp B).stamped baseLines
  have old := off.away gp dp ne (A:=pixels F) (fun _ hx => .inl hx)
  have cut := off.away gp dp ne (A:=cells (thickness γ) B) (fun _ hx => .inr hx)
  let J := faceSystem gp (thickness_rate dp) ne
  have all := J.promote old t
  have mask := J.promote cut m
  have pix {E : Finset Pixel} (sub : E ⊆ F) : pixels E ⊆ pixels F := Finset.image_mono _ sub
  have d := (all.sub (pix dom)).remove mask
  have p := all.sub (pix left)
  have q := all.sub (pix right)
  have u := coords_box L gp dp ne
  apply exterior_ready u d p.aligned q.aligned
  obtain ⟨j,h⟩ := pair
  rcases valid.2 with ⟨rfl,rfl⟩ | ⟨i,rfl⟩
  · have holes := hole_lines gp dp ne
    exact plain_rich (exterior_stamped u d) rfl (pix dom)
      (pix left) (pix right) t.aligned.rated m.aligned.rated
      (holes.stamped L).aligned.rated ((cell_lines gp B).off sep) (holes.off old) a.wide
  intro K near
  exact (raster_touch dp clear valid.1 near).elim

#print axioms raster_ready
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

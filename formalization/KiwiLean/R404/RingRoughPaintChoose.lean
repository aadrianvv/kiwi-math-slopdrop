import KiwiLean.R404.RingRoughPaintSquare

/-! Excluding countably many old levels still leaves arbitrarily
small radii for the marks. All marks use the same radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
theorem frequent_clean {Z : Set ℝ} (ct : Z.Countable) :
    ∃ᶠ δ in 𝓝[>] (0:ℝ), δ ∉ Z := by
  intro avoid
  obtain ⟨d,dp,ex⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp avoid
  obtain ⟨x,h,g⟩ := (ct.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr dp)
  exact ex g h

def FacesAvoid (γ δ : ℝ) (V : Finset ℝ) (W : Set ℝ) :=
  ∀ i : ↥V × Bool, faceLevel γ δ i ∉ W

theorem frequent_faces (γ : ℝ) (V : Finset ℝ) {W : Set ℝ} (ct : W.Countable) :
    ∃ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ FacesApart γ δ V ∧ FacesAvoid γ δ V W := by
  let f := fun i : ↥V × ↥V => (i.2.val*γ - i.1.val*γ)/2
  let g := fun i : ↥V × Bool × ↥W =>
    if i.2.1 then i.2.2.val-i.1.val*γ else i.1.val*γ-i.2.2.val
  have : Countable ↥W := ct.to_subtype
  have small := (countable_range f).union (countable_range g)
  refine ((frequent_clean small).and_eventually self_mem_nhdsWithin).mono ?_
  rintro δ ⟨out,dp⟩
  refine ⟨dp,?_,?_⟩
  · intro x hx y hy eq
    exact out (.inl ⟨(⟨x,hx⟩,⟨y,hy⟩),by unfold f;dsimp;linarith⟩)
  rintro ⟨x,b⟩ mem
  apply out
  exact .inr ⟨(x,b,⟨_,mem⟩),by cases b <;> simp [g,faceLevel]⟩

variable {γ δ : ℝ} {V : Finset ℝ} {W : Set ℝ}
theorem FacesAvoid.away (h : FacesAvoid γ δ V W) (gp : 0 < γ) (dp : 0 < δ)
    (ne : FacesApart γ δ V) {A : Banks} (s : (grades A : Set ℝ) ⊆ W) :
    (faceSystem gp (thickness_rate dp) ne).Away A :=
  fun i mem => h i (s mem)

variable {k : ℕ}

def coords (y : Tuple k) : Finset ℝ :=
  (Finset.univ.image fun i => (y i).1) ∪ (Finset.univ.image fun i => (y i).2)

theorem coords_box (L : Lines) (gp : 0 < γ) (dp : 0 < δ) {y : Tuple k}
    (ne : FacesApart γ δ (coords y)) (i : Fin k) :
    Stamped ((faceSystem gp (thickness_rate dp) ne).extend L)
      (box (fun n => points γ n y i) (thickness δ)) :=
  face_box L gp (thickness_rate dp) ne (z := y i)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

#print axioms frequent_faces
#print axioms coords_box
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

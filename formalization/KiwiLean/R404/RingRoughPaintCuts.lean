import KiwiLean.R404.RingRoughPaintPixels

/-! Every wall in a coarse mask or a paint disk uses exactly
one of its prescribed cuts, including the last lattice layer below
an integer cell boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Insertion
variable {I : Type} (J : Insertion I) {A B : Banks}

def Draws (A : Banks) := ∀ d ∈ A, ∀ f ∈ margins d, ∃ i, J.line i = f

theorem Draws.stamped {J : Insertion I} (h : J.Draws A) (L : Lines) :
    Stamped (J.extend L) A := by
  intro d hd f hf
  obtain ⟨i,rfl⟩ := h d hd f hf
  exact J.exact_at L i

theorem Draws.off {J : Insertion I} (h : J.Draws A) (b : J.Away B) :
    ∀ x ∈ grades A, x ∉ grades B := by
  intro x hx
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d,hd,mem⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨i,rfl⟩ := h d hd f mem
  rw [(J.rate i).grade_eq]
  exact b i
end Insertion

variable {γ δ : ℝ} {k : ℕ}

def cellSystem (gp : 0 < γ) : Insertion ℤ where
  loc j := j*γ
  line j n := j*((thickness γ n:ℤ)+1)-1
  rate j := by simpa only [sub_eq_add_neg] using (((thickness_rate gp).add 1).mul j).add (-1)
  split := by
    intro i j eq
    exact_mod_cast mul_right_cancel₀ gp.ne' eq

theorem cell_lines (gp : 0 < γ) (B : Finset Site) :
    (cellSystem gp).Draws (cells (thickness γ) B) := by
  intro d hd
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨⟨j.1,rfl⟩,⟨j.1+1,rfl⟩,⟨j.2,rfl⟩,⟨j.2+1,rfl⟩⟩

theorem hole_lines (gp : 0 < γ) (dp : 0 < δ) {y : Tuple k}
    (ne : FacesApart γ δ (coords y)) :
    (faceSystem gp (thickness_rate dp) ne).Draws
      (holes (fun n => points γ n y) (thickness δ)) := by
  intro d hd
  obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp hd
  obtain rfl := Finset.mem_singleton.mp mem
  have x : (y i).1 ∈ coords y :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have z : (y i).2 ∈ coords y :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨⟨(⟨_,x⟩,false),rfl⟩,⟨(⟨_,x⟩,true),rfl⟩,⟨(⟨_,z⟩,false),rfl⟩,⟨(⟨_,z⟩,true),rfl⟩⟩

#print axioms cell_lines
#print axioms hole_lines
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

import KiwiLean.R398.CardyGridRepair
import KiwiLean.R398.CardyGridPrimitive

/-!
# One primitive on the whole finite domain

Apply the rectangular primitive to a repaired form on a box containing
the given domain. Only the original increments on axial edges inside
the domain are used. No assumption that the domain is rectangular or
that its intersections with rows are connected is needed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def fieldOf (a b : Site → ℂ) (x y : Site) :=
  if y=x+east then a x else if y=x+north then b x else b (x-east)-a (x-east)

theorem corner_east (p : Site) (i j : ℕ) :
    corner p (i+1) j = corner p i j + east := by
  simp [corner,east,add_assoc]

theorem corner_north (p : Site) (i j : ℕ) :
    corner p i (j+1) = corner p i j + north := by
  simp [corner,north,add_assoc]

theorem horiz (a b : Site → ℂ) (p : Site) (i j : ℕ) :
    hor (fieldOf a b) p i j = a (corner p i j) := by
  simp [hor,corner_east,fieldOf]

theorem vertical (a b : Site → ℂ) (p : Site) (i j : ℕ) :
    vert (fieldOf a b) p i j = b (corner p i j) := by
  have ne : north ≠ east := by simp [north,east]
  simp [vert,corner_north,fieldOf,ne]

theorem diagonal (a b : Site → ℂ) (p : Site) (i j : ℕ) :
    diag (fieldOf a b) p i j = b (corner p i j)-a (corner p i j) := by
  have ne : north ≠ east+east := by simp [north,east]
  have ne' : east ≠ 0 := by simp [east]
  simp [diag,corner_east,corner_north,fieldOf,add_assoc,ne,ne']

variable {V : Set Site} {h v a b : Site → ℂ} {p : Site} {n : ℕ}

theorem closed_rect (zero : ∀ i < n, ∀ j < n, curl a b (corner p i j) = 0) :
    closedFaces (fieldOf a b) p n n := by
  intro i hi j hj
  rw [horiz,diagonal,vertical,horiz,vertical,corner_north,corner_east]
  have eq := zero i hi j hj
  unfold curl at eq
  constructor
  · ring
  · linear_combination -eq

theorem contain_grid (fin : V.Finite) :
    ∃ (p : Site) (n : ℕ), ∀ x ∈ V, ∃ i < n, ∃ j < n, x = corner p i j := by
  obtain ⟨N,hn⟩ := (fin.image siteRadius).bddAbove
  refine ⟨(-(N:ℤ),-(N:ℤ)),2*N+1,?_⟩
  intro x hx
  have sizes : max x.1.natAbs x.2.natAbs ≤ N := hn (mem_image_of_mem _ hx)
  refine ⟨(x.1+N).toNat,by omega,(x.2+N).toNat,by omega,?_⟩
  simp only [corner,Prod.ext_iff]
  omega

structure Potential (V : Set Site) (h v P : Site → ℂ) : Prop where
  east_step : ∀ x ∈ V, x+east ∈ V → P (x+east)-P x = h x
  north_step : ∀ x ∈ V, x+north ∈ V → P (x+north)-P x = v x

theorem primitive (dom : Domain V) (closed : ∀ x, complete V x → curl h v x = 0) :
    ∃ P, Potential V h v P := by
  obtain ⟨o,N,inc⟩ := contain_grid dom.1
  let S := (fun w : ℕ × ℕ => corner o w.1 w.2) '' (Iio N ×ˢ Iio N)
  have fin : S.Finite := ((finite_Iio N).prod (finite_Iio N)).image _
  obtain ⟨a,b,e,f⟩ := repair dom closed fin
  have faces := closed_rect (p := o) (n := N) (a := a) (b := b)
    (fun i hi j hj => f _ ⟨(i,j),⟨hi,hj⟩,rfl⟩)
  refine ⟨sitePrimitive (fieldOf a b) o,?_,?_⟩
  · intro x hx he
    obtain ⟨i,hi,j,hj,rfl⟩ := inc x hx
    rw [← corner_east,sitePrimitive_corner,sitePrimitive_corner,primitive_hor faces hi hj.le,
      horiz,e.1 _ hx he]
  · intro x hx he
    obtain ⟨i,hi,j,hj,rfl⟩ := inc x hx
    rw [← corner_north,sitePrimitive_corner,sitePrimitive_corner,primitive_vert,
      vertical,e.2 _ hx he]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

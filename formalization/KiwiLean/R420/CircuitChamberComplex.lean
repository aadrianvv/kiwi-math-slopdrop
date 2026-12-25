import KiwiLean.R420.CircuitContactChart
import KiwiLean.R420.CircuitExteriorGeometry
import KiwiLean.R420.CircuitGhostTrace
import KiwiLean.R420.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The genuine simplicial chamber on its actual set of vertices

An inactive inequality is not a vertex. Build the chamber's actual
complex on its contact coordinates, derive its full normalized parameter
rank, centeredness and positive affine-boundary presentation, and identify
the ghost-aware ambient face predicate with the complete feasible-basis
catalogue. No exterior or ghost face is supplied by the caller. -/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module P26a.FaceRing P26a.Koszul
set_option autoImplicit false
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {d : ℕ} {θ : Fin d→V→ℝ} {t : V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes H t

omit [DecidableEq V] in
theorem node_face (R : RowFrame H d) (simple : ∀z : N,(active t z.val).card=d) (S : Finset V) :
    basisFace R t S ↔ ∃z : N,S⊆active t z.val := by
  constructor
  · rintro ⟨F,ok,sub⟩
    obtain ⟨z,up⟩ := node_at_basis R F ok
    exact ⟨z,sub.trans up⟩
  rintro ⟨z,sub⟩
  let F : Bases V d := ⟨active t z.val,simple z⟩
  have eq : R.row F t=z.val := R.determines F _ _ (fun j hj=>(R.on_basis F t j hj).trans (mem_active.mp hj).symm)
  exact ⟨F,eq ▸ z.property.1,sub⟩

def chamberComplex (R : RowFrame H d) (f : W↪V) (live : ∀j,j∈Set.range f ↔ Contact H t j)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<t j)
    (simple : ∀z : N,(active t z.val).card=d) : Complex W where
  face S := basisFace R t (S.map f)
  empty := by
    obtain ⟨z,_⟩ := extend_to_node center (0 : H) (fun j=>(positive j).le)
    exact (node_face R simple _).mpr ⟨z,by simp⟩
  vertex w := by
    obtain ⟨y,ok,sharp⟩ := (live (f w)).mp ⟨w,rfl⟩
    obtain ⟨z,up⟩ := extend_to_node center y ok
    exact (node_face R simple _).mpr ⟨z,by simpa using up (mem_active.mpr sharp)⟩
  down sub h := by
    obtain ⟨F,ok,up⟩ := h
    exact ⟨F,ok,(Finset.map_subset_map.mpr sub).trans up⟩

omit [DecidableEq V] in
theorem chamber_ambient_faces (R : RowFrame H d) (f : W↪V)
    (live : ∀j,j∈Set.range f ↔ Contact H t j)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<t j)
    (simple : ∀z : N,(active t z.val).card=d) (S : Finset V) :
    Wall.sideFace f (chamberComplex R f live center positive simple) S ↔ basisFace R t S := by
  classical
  have eq (all : ∀j∈S,j∈Set.range f) : (Anchored.activePart f S).map f=S := by
    ext j
    rw [Finset.mem_map]
    exact ⟨fun ⟨w,hs,e⟩=>e ▸ Anchored.mem_activePart.mp hs,
      fun hj=>by obtain ⟨w,rfl⟩ := all j hj; exact ⟨w,Anchored.mem_activePart.mpr hj,rfl⟩⟩
  constructor
  · rintro ⟨all,face⟩
    change basisFace R t ((Anchored.activePart f S).map f) at face
    rwa [eq all] at face
  intro face
  obtain ⟨z,up⟩ := (node_face R simple S).mp face
  have all : ∀j∈S,j∈Set.range f := fun j hj=>(live j).mpr ⟨z.val,z.property.1,mem_active.mp (up hj)⟩
  exact ⟨all,show basisFace R t ((Anchored.activePart f S).map f) from by rw [eq all]; exact face⟩

omit [DecidableEq V] [Fintype V] [Fintype W] in
theorem contactMap_span (f : W→V) :
    LinearMap.range (contactMap H f t)=Submodule.span ℝ (Set.range (fun i j=>θ i (f j)/t (f j))) := by
  let A : (V→ℝ)→ₗ[ℝ] (W→ℝ) := {
    toFun y j := y (f j)/t (f j)
    map_add' a b := by funext j; exact add_div _ _ _
    map_smul' c a := by funext j; change c*a (f j)/t (f j)=c*(a (f j)/t (f j)); ring }
  change LinearMap.range (A.comp (H).subtype)=_
  rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_span,← Set.range_comp]
  rfl

theorem chamber_chart [Nonempty W] (R : RowFrame H d) (dim : finrank ℝ H=d)
    (f : W↪V) (live : ∀j,j∈Set.range f ↔ Contact H t j)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<t j)
    (simple : ∀z : N,(active t z.val).card=d) :
    let ψ : Fin d→W→ℝ := fun i j=>θ i (f j)/t (f j)
    Boundary (chamberComplex R f live center positive simple) (Submodule.span ℝ (Set.range (prepend 1 ψ))) ∧
     Centered ψ ∧ finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 ψ)))=d+1 := by
  classical
  let : Nonempty V := Nonempty.map f inferInstance
  let ψ : Fin d→W→ℝ := fun i j=>θ i (f j)/t (f j)
  let L := LinearMap.range (contactMap H f t)
  have eq : L=Submodule.span ℝ (Set.range ψ) := contactMap_span f
  have centred := contactMap_center f live positive center
  refine ⟨?_,?_,?_⟩
  · rw [Section.affineRows,← eq]
    intro S
    change basisFace R t (S.map f) ↔ PresentedFace _ S
    rw [contactMap_faces f live positive center f.injective,basisFace_iff_presented R t positive center simple,
        affine_tight_iff positive center]
    constructor
    · rintro ⟨x,ok,faces⟩
      exact ⟨x,ok,fun j=>faces ▸ mem_active⟩
    rintro ⟨x,ok,faces⟩
    exact ⟨x,ok,Finset.ext fun j=>mem_active.trans (faces j).symm⟩
  · intro y hy nn
    have a : -y∈L := L.neg_mem (eq ▸ hy)
    exact neg_eq_zero.mp (congrArg Subtype.val (centred ⟨-y,a⟩ (fun j=>neg_nonpos.mpr (nn j))))
  rw [Section.affineRows,← eq,sup_comm]
  have no : (1 : W→ℝ)∉L := by
    intro h
    let j : W := Classical.arbitrary W
    have z := congrArg (fun y : L=>y.val j) (centred ⟨-1,L.neg_mem h⟩ (fun _=>by norm_num))
    change (-1 : ℝ)=0 at z
    norm_num at z
  rw [Submodule.finrank_sup_span_singleton no,contactMap_rank f live positive center,dim]

#print axioms chamber_ambient_faces
#print axioms chamber_chart
end KiwiLean.R420.DualPivot

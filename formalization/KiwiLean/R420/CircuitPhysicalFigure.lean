import KiwiLean.R420.CircuitActiveInterpolation
import KiwiLean.R420.CircuitTangentRows
import KiwiLean.R420.CircuitFacetChart
import KiwiLean.R420.VertexFigure
import Mathlib.Tactic.FieldSimp

/-! # The angular space of an off-wall figure with missing physical coordinates

Work directly on a physical vertex type W embedded in the ambient inequalities V.
Translating the ambient tangent kernel at f(v) and then retaining the genuine
neighbors gives exactly the face-ring figure map on W. This requires neither
completeness of the physical circuit nor a simplified polyhedron on W.
-/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module P26a.FaceRing P26a.Koszul
set_option autoImplicit false
variable {V W : Type*} [DecidableEq W] {v : W} {H : Submodule ℝ (V→ℝ)}
    {t : V→ℝ} {d : ℕ}

def physicalAway (f : W↪V) (Δ : Complex W) (v : W) : Δ.Neighbors v↪Away (f v) where
  toFun j := ⟨f j.val,fun eq=>j.property.1.symm (f.injective eq)⟩
  inj' _ _ eq := Subtype.ext (f.injective (congrArg (fun z : Away (f v)=>z.val) eq))

theorem physical_figure_range (f : W↪V) (Δ : Complex W) (o : H) (apex : o.val (f v)=t (f v))
    (positive : ∀j,0<t j) (strict : ∀j,j≠f v → o.val j<t j) :
    (H.map (Wall.chartMap f t)).map (Figure.restrict Δ v (fun j=>o.val (f j)/t (f j))) =
      LinearMap.range (contactMap (LinearMap.range (tangentMap H (f v)))
        (physicalAway f Δ v) (tangentSlack t o (f v))) := by
  let T := (evalH H (f v)).ker
  let K := LinearMap.range (tangentMap H (f v))
  let π := Figure.restrict Δ v (fun j=>o.val (f j)/t (f j))
  have read (y : H) (j : Δ.Neighbors v) :
      π (Wall.chartMap f t y.val) j =
         (y.val (f j.val) - (y.val (f v)/t (f v))*o.val (f j.val))/(t (f j.val)-o.val (f j.val)) := by
    change (y.val (f j.val)/t (f j.val) - (y.val (f v)/t (f v))*(o.val (f j.val)/t (f j.val)))/(1-o.val (f j.val)/t (f j.val))=_
    have s := strict (f j.val) (fun e=>j.property.1.symm (f.injective e))
    have q : 1-o.val (f j.val)/t (f j.val) ≠ 0 := (sub_pos.mpr ((div_lt_one (positive _)).mpr s)).ne'
    field_simp [(positive (f j.val)).ne',(positive (f v)).ne',q,(sub_pos.mpr s).ne']
  apply le_antisymm
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    let h : H := ⟨y,hy⟩
    let k : T := ⟨h-(h.val (f v)/t (f v)) • o,LinearMap.mem_ker.mpr (by
      change h.val (f v)-(h.val (f v)/t (f v))*o.val (f v)=0
      rw [apex,div_mul_cancel₀ _ (positive _).ne',sub_self])⟩
    refine ⟨⟨tangentMap H (f v) k,k,rfl⟩,?_⟩
    funext j
    exact (read h j).symm
  rintro _ ⟨⟨_,⟨y,rfl⟩⟩,rfl⟩
  refine ⟨Wall.chartMap f t y.val.val,⟨y.val.val,y.val.property,rfl⟩,?_⟩
  funext j
  have zero : y.val.val (f v)=0 := LinearMap.mem_ker.mp y.property
  change π (Wall.chartMap f t y.val.val) j=y.val.val (f j.val)/(t (f j.val)-o.val (f j.val))
  rw [read,zero,zero_div,zero_mul,sub_zero]

variable [Fintype W] [DecidableEq V] [Fintype V] {e : ℕ} {u : V→ℝ}
    {θ : Fin d→V→ℝ} {C : Finset V}
local notation "A" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes A t

theorem physical_figure_frame (f : W↪V) (Δ : Complex W) [Fintype (Δ.Neighbors v)] [Nonempty (Δ.Neighbors v)]
    (R : RowFrame A d) (dim : finrank ℝ A=d) (size : e+1=d)
    (center : ∀x : A,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<t j)
    (sing : N) (tightC : active t sing.val=C) (simple : ∀n : N,n≠sing → (active t n.val).card=d)
    (near : ExteriorData R t sing u) (outside : f v∉C)
    (present : ∀S,Wall.sideFace f Δ S ↔ basisFace R u S) :
    let ψ := Wall.rowChart θ f t
    ∃ (x : W→ℝ) (φ : Fin e→Δ.Neighbors v→ℝ), Figure.Peak v x ∧
      x∈Submodule.span ℝ (Set.range ψ) ∧
      (Submodule.span ℝ (Set.range ψ)).map (Figure.restrict Δ v x) = Submodule.span ℝ (Set.range φ) ∧
      Boundary (Δ.link v) (Submodule.span ℝ (Set.range (prepend 1 φ))) ∧
      Centered φ ∧ finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ)))=e+1 := by
  classical
  let ψ := Wall.rowChart θ f t
  have list (S : Finset W) : Δ.face S ↔ basisFace R u (S.map f) :=
    (Wall.mapped_physical_face f Δ S).symm.trans (present _)
  have vf : basisFace R u {f v} := by simpa using (list _).mp (Δ.vertex v)
  obtain ⟨o,one,peak,slack⟩ := outside_peak R center sing tightC simple near outside vf positive
  let x := fun j=>o.val (f j)/t (f j)
  have apex : o.val (f v)=t (f v) := (div_eq_one_iff_eq (positive _).ne').mp one
  have strict j hj : o.val j<t j := sub_pos.mp (slack j hj)
  let a := physicalAway f Δ v
  have neigh (j : Away (f v)) : j∈Set.range a ↔ basisFace R u {f v,j.val} := by
    constructor
    · rintro ⟨k,rfl⟩
      change basisFace R u {f v,f k.val}
      simpa using (list _).mp k.property.2
    intro face
    obtain ⟨k,eq⟩ := ((present _).mpr face).1 j.val (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have diff : v≠k := fun e=>j.property (eq.symm.trans (congrArg f e.symm))
    have pair : Δ.face {v,k} := (list _).mpr (by simpa [eq] using face)
    exact ⟨⟨k,diff,pair⟩,Subtype.ext eq⟩
  let K := LinearMap.range (tangentMap A (f v))
  let L := LinearMap.range (contactMap K a (tangentSlack t o (f v)))
  obtain ⟨rank,centered,faces⟩ := facet_chart R dim center positive sing tightC simple near
    outside o apex strict a neigh
  have rank' : finrank ℝ L=e := Nat.add_right_cancel (rank.trans size.symm)
  let b := finBasisOfFinrankEq ℝ L rank'
  let φ : Fin e→Δ.Neighbors v→ℝ := fun i=>(b i).val
  have eq : L=Submodule.span ℝ (Set.range φ) := by
    have z := congrArg (Submodule.map L.subtype) b.span_eq
    rw [Submodule.map_span,←Set.range_comp,Submodule.map_subtype_top] at z
    exact z.symm
  have norm : (A).map (Wall.chartMap f t)=Submodule.span ℝ (Set.range ψ) := Wall.chart_span f t
  refine ⟨x,φ,⟨one,fun j ne=>peak (f j) (fun e=>ne (f.injective e))⟩,?_,?_,?_,?_,?_⟩
  · rw [←norm];exact ⟨o.val,o.property,rfl⟩
  · rw [←norm,←eq]
    exact physical_figure_range f Δ o apex positive strict
  · rw [Section.affineRows,←eq]
    intro S
    have same : (S.map a).map (Function.Embedding.subtype _)= (S.image Subtype.val).map f := by
      rw [Finset.map_map,Finset.map_eq_image,Finset.map_eq_image,Finset.image_image]
      rfl
    change Δ.face (insert v (S.image Subtype.val)) ↔ PresentedFace ((ℝ ∙ (1 : Δ.Neighbors v→ℝ))⊔L) S
    rw [list,Finset.map_insert,←same]
    exact (faces S).symm
  · intro y hy nn
    have a' : -y∈L := L.neg_mem (by rwa [eq])
    exact neg_eq_zero.mp (congrArg Subtype.val (centered ⟨-y,a'⟩ (fun j=>neg_nonpos.mpr (nn j))))
  rw [Section.affineRows,←eq,sup_comm]
  have no : (1 : Δ.Neighbors v→ℝ)∉L := by
    intro h
    let j : Δ.Neighbors v := Classical.arbitrary _
    have z := congrArg (fun y : L=>y.val j) (centered ⟨-1,L.neg_mem h⟩ (fun _=>by norm_num))
    change (-1 : ℝ)=0 at z
    norm_num at z
  rw [Submodule.finrank_sup_span_singleton no,rank']

#print axioms physical_figure_range
#print axioms physical_figure_frame
end KiwiLean.R420.DualPivot

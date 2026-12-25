import KiwiLean.R420.CircuitPhysicalFigure
import KiwiLean.R420.CircuitPhysicalKernel
import KiwiLean.R420.CircuitFigureMonomial
import KiwiLean.R420.CircuitOffLinkSign
import KiwiLean.R420.FigureInduction

/-! # The entire smaller physical side stays regular at the singular support

Every genuine outside vertex has the positive square required by the
vertex sum. Its lower-dimensional input is constructed on precisely the
physical neighboring vertices. Together with the missing-simplex test,
this gives actual wall Lefschetz injectivity on the smaller side,
including singleton (vertex disappearance) flips. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false
universe w
variable {V W : Type w} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {d e i r : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {u t : V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t

omit [DecidableEq V] [DecidableEq W] in
theorem physical_facet_through (f : W↪V) (Δ : Complex W) (R : DualPivot.RowFrame H d)
    (present : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R u S) (v : W) :
    ∃F : Facet Δ d,v∈F.val := by
  classical
  have sv : sideFace f Δ (({v} : Finset W).map f) := (mapped_physical_face f Δ _).mpr (Δ.vertex v)
  obtain ⟨B,ok,sub⟩ := (present _).mp sv
  have has := (present _).mpr ⟨B,ok,Finset.Subset.rfl⟩
  let S := Anchored.activePart f B.val
  have eq : S.map f=B.val := by
    ext j
    rw [Finset.mem_map]
    exact ⟨fun ⟨k,hk,h⟩=>h ▸ Anchored.mem_activePart.mp hk,
      fun hj=>by rcases has.1 j hj with ⟨k,rfl⟩;exact ⟨k,Anchored.mem_activePart.mpr hj,rfl⟩⟩
  have card : S.card=d := (Finset.card_map f).symm.trans ((congrArg Finset.card eq).trans B.property)
  exact ⟨⟨S,has.2,card⟩,Anchored.mem_activePart.mpr (sub (Finset.mem_map.mpr ⟨v,Finset.mem_singleton_self v,rfl⟩))⟩

theorem physical_outside_hr (f : W↪V) (Δ : Complex W) (R : DualPivot.RowFrame H d)
    (dim : finrank ℝ H=d) (size : e+1=d) (degree : i+i+r=e) (big : 2≤d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (sing : N) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀n : N,n≠sing → (DualPivot.active t n.val).card=d) (near : DualPivot.ExteriorData R t sing u)
    (present : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R u S) (z : Centered (rowChart θ f t))
    (lower : HRIn.{w} e) (tr : Canonical.Ring Δ (rowChart θ f t)→ₗ[ℝ] ℝ)
    (pos : PositiveTrace Δ (rowChart θ f t) tr) :
    OutsideSigns Δ (rowChart θ f t) (Anchored.activePart f C) 1 tr i r := by
  classical
  intro a ha kernel v outside nz
  have off : f v∉C := fun h=>outside (Anchored.mem_activePart.mpr h)
  obtain ⟨F,vF⟩ := physical_facet_through f Δ R present v
  have en : (F.val.erase v).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one vF; have := F.property.2;omega)
  obtain ⟨j,hj⟩ := en
  obtain ⟨ne,jF⟩ := Finset.mem_erase.mp hj
  let : Nonempty (Δ.Neighbors v) := ⟨⟨j,ne.symm,Δ.down
    (Finset.insert_subset_iff.mpr ⟨vF,Finset.singleton_subset_iff.mpr jF⟩) F.property.1⟩⟩
  obtain ⟨x,φ,pk,hx,m,b,cz,rank⟩ := DualPivot.physical_figure_frame (v:=v) f Δ R dim size center positive
    sing tightC simple near off present
  obtain ⟨G,image⟩ := DualPivot.figure_facet_image pk m size F vF
  obtain ⟨τ,loc⟩ := PositiveTrace.exists_trace b cz rank
  exact offC_facet_link pos loc degree size (Figure.slice pk hx m z)
    (Figure.support pk m) F vF G image (fun τ h=>lower _ _ _ b cz rank τ h i r degree)
    a ha kernel nz

theorem smaller_wall_regular_from_lower (f : W↪V) (Δ : Complex W) (R : DualPivot.RowFrame H d)
    (dim : finrank ℝ H=d) (size : e+1=d) (degree : i+i+r=e) (big : 2≤d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (sing : N) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀n : N,n≠sing → (DualPivot.active t n.val).card=d) (near : DualPivot.ExteriorData R t sing u)
    (present : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R u S) (z : Centered (rowChart θ f t))
    (fit : DeleteFit θ C) {S : Finset V} (sub : S⊆C) (bad : ¬sideFace f Δ S) (small : i+S.card≤d)
    (lower : HRIn.{w} e) (tr : Canonical.Ring Δ (rowChart θ f t)→ₗ[ℝ] ℝ)
    (pos : PositiveTrace Δ (rowChart θ f t) tr) :
    Regular ((linear Δ (rowChart θ f t))^i) (Origin.descend Δ (rowChart θ f t) 1 ^ (r+1)) :=
  smaller_wall_regular f Δ t positive fit sing tightC sub bad small (by omega) tr pos.1
    (physical_outside_hr f Δ R dim size degree big positive center sing tightC simple near present z lower tr pos)

#print axioms smaller_wall_regular_from_lower
end KiwiLean.R420.Wall

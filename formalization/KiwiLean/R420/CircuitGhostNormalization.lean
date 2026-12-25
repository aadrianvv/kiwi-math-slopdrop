import KiwiLean.R420.CircuitGhostTrace
import KiwiLean.R420.CircuitExteriorGeometry

/-! # Normalize both actual wall traces on only one genuine common facet

The vertex sets on the two sides can differ. The incidence facts come
from the actual exposed wall, not from assumptions about a comparison
pairing. The only required scalar data are positive degrees on one
common exterior facet; no other facet degrees need be compared. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {t u v₁ : V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t
local notation "M" => MvPolynomial V ℝ

theorem ghost_trace_on_tangent {f : W→V} {g : U→V}
    (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ)
    (R : DualPivot.RowFrame H d) (sing x₀ : N) (ne : x₀≠sing)
    (tightC : DualPivot.active t sing.val=C)
    (simple : ∀x : N,x≠sing → (DualPivot.active t x.val).card=d)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (left : DualPivot.ExteriorData R t sing u) (right : DualPivot.ExteriorData R t sing v₁)
    (fl : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R u S)
    (fr : ∀S,sideFace g Γ S ↔ DualPivot.basisFace R v₁ S)
    (pos : 0<ambientTrace i₀ Δ tr (Anchored.product (DualPivot.active t x₀.val)))
    (pos' : 0<ambientTrace i₁ Γ τ (Anchored.product (DualPivot.active t x₀.val))) :
    ∃ c : ℝ, 0<c ∧ ∀ b : V→ℝ,(∃h∈H,∀j∈C,h j=b j) → ∀ {k : ℕ}, k+1=d → ∀ p : M,p.IsHomogeneous k →
       ambientTrace i₀ Δ tr (Anchored.linear b*p)=c*ambientTrace i₁ Γ τ (Anchored.linear b*p) := by
  classical
  let A := ambientTrace i₀ Δ tr
  let B := ambientTrace i₁ Γ τ
  let F₀ := DualPivot.active t x₀.val
  let c := A (Anchored.product F₀)/B (Anchored.product F₀)
  let L := A-c • B
  let live S := DualPivot.basisFace R u S ∨ DualPivot.basisFace R v₁ S
  let Z (x : N) : Prop := L (Anchored.product (DualPivot.active t x.val))=0
  have eq (p : M) : L p=A p-c*B p := rfl
  have base : Z x₀ := by
    change L (Anchored.product F₀)=0
    rw [eq,show c*B (Anchored.product F₀)=A (Anchored.product F₀) from div_mul_cancel₀ _ pos'.ne',sub_self]
  have zero (S : Finset V) (dead : ¬live S) (p : M) : L (Anchored.product S*p)=0 := by
    rw [eq]
    change ambientTrace i₀ Δ tr _ - c*ambientTrace i₁ Γ τ _=0
    rw [ambient_dead i₀ Δ tr (fun x => dead (.inl ((fl _).mp x))),
      ambient_dead i₁ Γ τ (fun x => dead (.inr ((fr _).mp x))),mul_zero,sub_zero]
  have row (h : V→ℝ) (inH : h∈H) (p : M) : L (Anchored.linear h*p)=0 := by
    rw [eq]
    change ambientTrace i₀ Δ tr _ - c*ambientTrace i₁ Γ τ _=0
    rw [ambient_row i₀ Δ tr inH,ambient_row i₁ Γ τ inH,mul_zero,sub_zero]
  have fit (S : Finset V) (ls : live S) (j : V) (_ : j∈S) :
      ∃ h∈H,∀k∈S,h k=if k=j then 1 else 0 := by
    have e : ∃F : DualPivot.Bases V d,S⊆F.val := by
      rcases ls with ⟨F,_,sub⟩|⟨F,_,sub⟩ <;> exact ⟨F,sub⟩
    obtain ⟨F,sub⟩ := e
    let x := R.row F (fun a => if a=j then 1 else 0)
    exact ⟨x.val,x.property,fun a ha => R.on_basis F _ a (sub ha)⟩
  have elim (S : Finset V) (ls : live S) (j : V) (js : j∈S) :
      ∃ h : V→ℝ,(∀a∈S,h a=if a=j then 1 else 0) ∧ ∀p : M,L (Anchored.linear h*p)=0 := by
    obtain ⟨h,inH,co⟩ := fit S ls j js
    exact (show ∃ h : V→ℝ,(∀a∈S,h a=if a=j then 1 else 0) ∧ ∀p : M,L (Anchored.linear h*p)=0
      from ⟨h,co,row h inH⟩)
  have geo := DualPivot.geometric_exterior R sing tightC simple left right
  have sym {x y : N} (a : DualPivot.Adjacent t x y) : DualPivot.Adjacent t y x := by
    obtain ⟨i,ix,j,jx,changed⟩ := a
    have ij : i≠j := fun e => jx (e ▸ ix)
    rw [DualPivot.Adjacent,changed]
    refine ⟨j,Finset.mem_insert_self _ _,i,?_,?_⟩
    · simp [ij]
    rw [Finset.erase_insert (fun h => jx (Finset.mem_of_mem_erase h)),Finset.insert_erase ix]
  have transport (x y : N) (xs : x≠sing) (ys : y≠sing) (adj : DualPivot.Adjacent t x y) : Z x=Z y := by
    let dead := fun S b => show L (Anchored.product S)=0 from by simpa only [mul_one] using zero S b 1
    exact propext ⟨Anchored.ridge_transport L dead elim (geo.2.2 x y xs ys adj),
       Anchored.ridge_transport L dead elim (geo.2.2 y x ys xs (sym adj))⟩
  have ready (x : N) (ne : x≠sing) : (DualPivot.active t x.val).card=d ∧
      ∀j∈DualPivot.active t x.val,∃h : H,DualPivot.CardinalAt (DualPivot.active t x.val) j h := by
    let F : DualPivot.Bases V d := ⟨DualPivot.active t x.val,simple x ne⟩
    refine ⟨simple x ne,fun j _ => ⟨R.row F (fun a => if a=j then -1 else 0),?_⟩⟩
    intro k kF
    exact R.on_basis F _ k kF
  have ext (S : Finset V) (sz : S.card=d) (out : ∃j∈S,j∉C) : L (Anchored.product S)=0 := by
    by_cases ls : live S
    · obtain ⟨x,nx,rfl⟩ := geo.2.1 S sz out ls
      exact Eq.mp (DualPivot.exterior_connected sing center ready Z transport x₀ x ne nx) base
    simpa only [mul_one] using zero S ls 1
  refine ⟨c,div_pos pos pos',fun b exposing {k} sz p hp => ?_⟩
  exact sub_eq_zero.mp (Anchored.exposed_cancel sz L H live zero fit row b C exposing ext p hp)

theorem ghost_trace_normalization {f : W→V} {g : U→V}
    (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ)
    (R : DualPivot.RowFrame H d) (sing x₀ : N) (ne : x₀≠sing)
    (tightC : DualPivot.active t sing.val=C)
    (simple : ∀x : N,x≠sing → (DualPivot.active t x.val).card=d)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (left : DualPivot.ExteriorData R t sing u) (right : DualPivot.ExteriorData R t sing v₁)
    (fl : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R u S)
    (fr : ∀S,sideFace g Γ S ↔ DualPivot.basisFace R v₁ S)
    (pos : 0<ambientTrace i₀ Δ tr (Anchored.product (DualPivot.active t x₀.val)))
    (pos' : 0<ambientTrace i₁ Γ τ (Anchored.product (DualPivot.active t x₀.val))) :
    ∃ c : ℝ, 0<c ∧ ∀ {k : ℕ}, k+1=d → ∀ p : M,p.IsHomogeneous k →
       ambientTrace i₀ Δ tr (Anchored.linear t*p)=c*ambientTrace i₁ Γ τ (Anchored.linear t*p) := by
  obtain ⟨c,cp,trace⟩ := ghost_trace_on_tangent i₀ i₁ Δ Γ tr τ R sing x₀ ne tightC simple
    center left right fl fr pos pos'
  have exposing : ∃h∈H,∀j∈C,h j=t j :=
    ⟨sing.val.val,sing.val.property,fun j hj => DualPivot.mem_active.mp (tightC ▸ hj)⟩
  exact ⟨c,cp,trace t exposing⟩

#print axioms ghost_trace_on_tangent
#print axioms ghost_trace_normalization
end KiwiLean.R420.Wall


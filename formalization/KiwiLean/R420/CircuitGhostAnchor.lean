import KiwiLean.R420.CircuitGhostNormalization
import KiwiLean.R420.CircuitActiveVariables
import KiwiLean.R420.PositiveTrace

/-! # The common wall calibration is automatic for physical positive traces

A centered positive support polytope always has a vertex other than the
exceptional one (when the latter has any tight inequality). At this
ordinary vertex the ambient squarefree monomial is the literal monomial of
a physical facet on each side, even if other coordinates disappear.
This removes the scalar calibration hypothesis from the wall comparison.
-/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {t u v₁ : V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t

omit [DecidableEq V] in
theorem exterior_anchor (sing : N) (tightC : DualPivot.active t sing.val=C) (nc : C.Nonempty)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0) :
    ∃ z : N,z≠sing := by
  obtain ⟨a,aC⟩ := nc
  have asharp := DualPivot.mem_active.mp (tightC ▸ aC)
  have pick : ∃j,DualPivot.Contact H t j ∧ sing.val.val j<0 := by
    by_contra! h
    have z := DualPivot.centered_by_contact positive center (-sing.val) (fun j hj => neg_nonpos.mpr (h j hj))
    have vz := congrArg (fun y : H=>y.val a) (neg_eq_zero.mp z)
    exact (positive a).ne' (asharp.symm.trans vz)
  obtain ⟨j,⟨y,ok,sharp⟩,neg⟩ := pick
  obtain ⟨z,sub⟩ := DualPivot.extend_to_node center y ok
  have zsharp := DualPivot.mem_active.mp (sub (DualPivot.mem_active.mpr sharp))
  exact ⟨z,fun eq => (neg.trans (positive _)).ne (eq ▸ zsharp)⟩

omit [DecidableEq V] [Fintype V] in
theorem physical_anchor {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (pos : PositiveTrace Δ (rowOn θ f) tr)
    {F : Finset V} (face : sideFace f Δ F) (sz : F.card=d) :
    0<ambientTrace inj Δ tr (Anchored.product F) := by
  classical
  have all : (Anchored.activePart f F).image f=F := by
    ext j
    rw [Finset.mem_image]
    exact ⟨fun ⟨k,hk,h⟩=>h ▸ Anchored.mem_activePart.mp hk,
      fun hj=>by obtain ⟨k,rfl⟩ := face.1 j hj; exact ⟨k,Anchored.mem_activePart.mpr hj,rfl⟩⟩
  have card : (Anchored.activePart f F).card=d := by
    rw [← Finset.card_image_of_injective _ inj,all,sz]
  let facet : Facet Δ d := ⟨Anchored.activePart f F,face.2,card⟩
  change 0<tr (Canonical.project Δ (rowOn θ f) (MvPolynomial.killCompl inj (Anchored.product F)))
  rw [Anchored.ghost_product_live inj F face.1,Anchored.product,map_prod]
  exact pos.2 facet

theorem positive_wall_normalization {f : W→V} {g : U→V}
    (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ) (htr : PositiveTrace Δ (rowOn θ f) tr)
    (hτ : PositiveTrace Γ (rowOn θ g) τ) (R : DualPivot.RowFrame H d) (sing : N)
    (tightC : DualPivot.active t sing.val=C) (nc : C.Nonempty)
    (simple : ∀x : N,x≠sing → (DualPivot.active t x.val).card=d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (left : DualPivot.ExteriorData R t sing u) (right : DualPivot.ExteriorData R t sing v₁)
    (fl : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R u S)
    (fr : ∀S,sideFace g Γ S ↔ DualPivot.basisFace R v₁ S) :
    ∃ c : ℝ, 0<c ∧ ∀ {k : ℕ}, k+1=d → ∀ p : MvPolynomial V ℝ,p.IsHomogeneous k →
       ambientTrace i₀ Δ tr (Anchored.linear t*p)=c*ambientTrace i₁ Γ τ (Anchored.linear t*p) := by
  obtain ⟨z,ne⟩ := exterior_anchor sing tightC nc positive center
  obtain ⟨l,r⟩ := (DualPivot.geometric_exterior R sing tightC simple left right).1 z ne
  exact ghost_trace_normalization i₀ i₁ Δ Γ tr τ R sing z ne tightC simple center left right fl fr
    (physical_anchor i₀ Δ tr htr ((fl _).mpr l) (simple z ne))
    (physical_anchor i₁ Γ τ hτ ((fr _).mpr r) (simple z ne))

#print axioms positive_wall_normalization
end KiwiLean.R420.Wall

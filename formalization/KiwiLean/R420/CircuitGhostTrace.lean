import KiwiLean.R420.CircuitGhostCancellation
import KiwiLean.R420.CircuitWallFeasibility
import KiwiLean.P26a.Squarefree
import KiwiLean.P26a.FaceReduction

/-! # The common exposed-wall trace on different physical active vertex sets

Singleton insertion/deletion can change the active variable type. Instead
of treating a missing variable as a face, specialize the common ambient
representative to each side by setting its genuinely absent variables to
zero. Both genuine quotient traces then cancel on all wall multiples,
provided their outside top-face calibrations agree. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ}
local notation "M" => MvPolynomial V ℝ
local notation "H" => (Submodule.span ℝ (Set.range θ))

def rowOn (θ : Fin d→V→ℝ) (f : W→V) : Fin d→W→ℝ := fun i j => θ i (f j)

omit [Fintype V] [Fintype W] in
theorem restrict_row (f : W→V) {b : V→ℝ} (hb : b∈H) :
    (fun w => b (f w))∈ Submodule.span ℝ (Set.range (rowOn θ f)) := by
  induction hb using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ h g => exact Submodule.add_mem _ h g
  | smul a b _ h => exact Submodule.smul_mem _ a h

def ambientTrace {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) : M→ₗ[ℝ] ℝ :=
  (tr.comp (Canonical.project Δ (rowOn θ f)).toLinearMap).comp (killCompl inj).toLinearMap

def sideFace (f : W→V) (Δ : Complex W) (S : Finset V) : Prop :=
  (∀j∈S,j∈Set.range f) ∧ Δ.face (Anchored.activePart f S)

theorem ambient_row {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) {h : V→ℝ} (hm : h∈H) (p : M) :
    ambientTrace inj Δ tr (Anchored.linear h*p)=0 := by
  let Q := Canonical.project Δ (rowOn θ f)
  have eq : killCompl inj (Anchored.linear h)=form (fun w => h (f w)) := ghost_support_form inj h
  have z : Q (form (fun w => h (f w)))=0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr ((form_mem_iff (Δ:=Δ) _).mpr (restrict_row f hm))
  change tr (Q (killCompl inj (Anchored.linear h*p)))=0
  rw [map_mul,eq,map_mul,z,zero_mul,map_zero]

theorem ambient_dead {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) {S : Finset V} (dead : ¬sideFace f Δ S) (p : M) :
    ambientTrace inj Δ tr (Anchored.product S*p)=0 := by
  classical
  let Q := Canonical.project Δ (rowOn θ f)
  change tr (Q (killCompl inj (Anchored.product S*p)))=0
  rw [map_mul,map_mul]
  suffices z : Q (killCompl inj (Anchored.product S))=0 by rw [z,zero_mul,map_zero]
  by_cases live : ∀j∈S,j∈Set.range f
  · rw [Anchored.ghost_product_live inj S live,Anchored.product,map_prod]
    exact nonface_zero (fun face => dead ⟨live,face⟩)
  push Not at live
  rw [Anchored.ghost_product_dead inj S live,map_zero]

theorem ghost_wall_trace {f : W→V} {g : U→V}
    (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ) (R : DualPivot.RowFrame H d)
    (fit : ∀ S,sideFace f Δ S ∨ sideFace g Γ S → ∃ F : DualPivot.Bases V d,S ⊆ F.val)
    (t : V→ℝ) (C : Finset V) (exposed : ∃ h∈H,∀j∈C,h j=t j)
    (outside : ∀ S : Finset V, S.card=d → (∃j∈S,j∉C) →
       ambientTrace i₀ Δ tr (Anchored.product S)=ambientTrace i₁ Γ τ (Anchored.product S))
    {k : ℕ} (size : k+1=d) (p : M) (hp : p.IsHomogeneous k) :
    ambientTrace i₀ Δ tr (Anchored.linear t*p)=ambientTrace i₁ Γ τ (Anchored.linear t*p) := by
  classical
  let L := ambientTrace i₀ Δ tr-ambientTrace i₁ Γ τ
  let live S := sideFace f Δ S ∨ sideFace g Γ S
  apply sub_eq_zero.mp
  apply Anchored.exposed_cancel size L H live _ _ _ t C exposed _ p hp
  · intro S dead q
    change ambientTrace i₀ Δ tr _ - ambientTrace i₁ Γ τ _ = 0
    rw [ambient_dead i₀ Δ tr (fun x => dead (.inl x)),ambient_dead i₁ Γ τ (fun x => dead (.inr x)),sub_zero]
  · intro S ok j _
    obtain ⟨F,sub⟩ := fit S ok
    let x := R.row F (fun a => if a=j then 1 else 0)
    exact ⟨x.val,x.property,fun a ha => R.on_basis F _ a (sub ha)⟩
  · intro h hm q
    change ambientTrace i₀ Δ tr _ - ambientTrace i₁ Γ τ _=0
    rw [ambient_row i₀ Δ tr hm,ambient_row i₁ Γ τ hm,sub_zero]
  exact fun S sD ext => sub_eq_zero.mpr (outside S sD ext)

#print axioms ambient_row
#print axioms ambient_dead
#print axioms ghost_wall_trace
end KiwiLean.R420.Wall

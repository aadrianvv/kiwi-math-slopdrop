import KiwiLean.P26a.Squarefree
import KiwiLean.R420.DiagonalPolynomial

/-! Actual diagonal coordinate transport on the reduced face ring.
An arbitrary positive reciprocal support scaling maps the old support
class to the new unit support and preserves positive facet traces. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} (Δ : Complex V)
    (θ φ : Fin d → V → ℝ) (c : V→ℝ)
    (rel : ∀ i v, θ i v*c v = φ i v)
local notation "P" => Canonical.project Δ θ
local notation "Q" => Canonical.project Δ φ
local notation "A" => Canonical.Ring Δ θ
local notation "B" => Canonical.Ring Δ φ
local notation "U" => linear Δ θ
local notation "W" => linear Δ φ

include rel in
theorem diag_relation : ∀ p∈Δ.reduced θ, ((Q).comp (diagHom c)) p=0 := by
  suffices h : Δ.reduced θ ≤ RingHom.ker ((Q).comp (diagHom c)).toRingHom from
    fun _ hp => h hp
  rw [Complex.reduced]
  apply sup_le
  · apply Complex.ideal_le
    intro s hs
    rw [RingHom.mem_ker]
    change Q (diagHom c (mon ℝ s))=0
    rw [mon,diag_mon,map_smul,map_prod]
    change (∏ i ∈ s,c i) • square Δ φ s=0
    rw [nonface_zero hs.1,smul_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    change Q (diagHom c (form (θ i)))=0
    rw [form,diag_form]
    simp_rw [rel i]
    change Q (form (φ i))=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))

def diagRingHom : A →ₐ[ℝ] B :=
  Ideal.Quotient.liftₐ _ ((Q).comp (diagHom c)) (diag_relation Δ θ φ c rel)

theorem diag_project (p : MvPolynomial V ℝ) :
    diagRingHom Δ θ φ c rel (P p) = Q (diagHom c p) := rfl

theorem diag_vertex (v : V) :
    diagRingHom Δ θ φ c rel (vertex Δ θ v) = c v • vertex Δ φ v := by
  rw [vertex,diag_project,diag_X,map_smul]
  rfl

theorem diag_square (s : Finset V) :
    diagRingHom Δ θ φ c rel (square Δ θ s) =
      (∏ v ∈ s,c v) • square Δ φ s := by
  rw [square,map_prod]
  simp_rw [diag_vertex]
  exact Finset.prod_smul s c (vertex Δ φ)

theorem diag_support (t : V→ℝ) :
    diagRingHom Δ θ φ c rel (P (form t)) = Q (form (fun i=>t i*c i)) := by
  rw [diag_project,form,diag_form]
  rfl

variable (nz : ∀ i,c i≠0)

omit [Fintype V] in
include rel nz in
theorem recip_rel : ∀ i v, φ i v * (c v)⁻¹ = θ i v := by
  intro i v
  rw [← rel,mul_assoc,mul_inv_cancel₀ (nz v),mul_one]

def diagRingEquiv : A ≃ₐ[ℝ] B :=
  AlgEquiv.ofAlgHom (diagRingHom Δ θ φ c rel)
    (diagRingHom Δ φ θ (fun i=>(c i)⁻¹) (recip_rel θ φ c rel nz)) (by
      apply AlgHom.ext
      intro q
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (Δ.reduced φ) q
      change diagRingHom Δ θ φ c rel
        (diagRingHom Δ φ θ (fun i=>(c i)⁻¹) (recip_rel θ φ c rel nz) (Q p)) = Q p
      rw [diag_project,diag_project]
      change Q (diagEquiv c nz ((diagEquiv c nz).symm p)) = _
      rw [AlgEquiv.apply_symm_apply]) (by
      apply AlgHom.ext
      intro q
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (Δ.reduced θ) q
      change diagRingHom Δ φ θ (fun i=>(c i)⁻¹) (recip_rel θ φ c rel nz)
        (diagRingHom Δ θ φ c rel (P p)) = P p
      rw [diag_project,diag_project]
      change P ((diagEquiv c nz).symm (diagEquiv c nz p)) = _
      rw [AlgEquiv.symm_apply_apply])

include rel nz in
theorem diag_linear : (U).map (diagRingEquiv Δ θ φ c rel nz).toLinearMap = W := by
  rw [linear,Submodule.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change diagRingHom Δ θ φ c rel (vertex Δ θ v) ∈ W
    rw [diag_vertex]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self v))
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    have mem : diagRingHom Δ θ φ c rel (vertex Δ θ v) ∈
        Submodule.span ℝ (Set.range ((diagRingEquiv Δ θ φ c rel nz).toLinearMap ∘ vertex Δ θ)) :=
      Submodule.subset_span ⟨v,rfl⟩
    rw [diag_vertex] at mem
    have h := Submodule.smul_mem _ (c v)⁻¹ mem
    rwa [smul_smul,inv_mul_cancel₀ (nz v),one_smul] at h

include rel nz in
theorem diag_grade (i : ℕ) : (U^i).map (diagRingEquiv Δ θ φ c rel nz).toLinearMap = W^i := by
  rw [← diag_linear Δ θ φ c rel nz]
  change (U^i).map (diagRingEquiv Δ θ φ c rel nz).toAlgHom.toLinearMap =
    ((U).map (diagRingEquiv Δ θ φ c rel nz).toAlgHom.toLinearMap)^i
  rw [Submodule.map_pow]

#print axioms diagRingEquiv
#print axioms diag_grade
end KiwiLean.R420.Wall

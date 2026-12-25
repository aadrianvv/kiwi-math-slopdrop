import KiwiLean.R420.DiagonalFaceRing
import KiwiLean.R420.PositiveTrace

noncomputable section
namespace KiwiLean.R420.Wall
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} (Δ : Complex V)
    (θ φ : Fin d → V → ℝ) (c : V→ℝ) (rel : ∀ i v, θ i v*c v = φ i v)
    (nz : ∀ i,c i≠0)
local notation "A" => Canonical.Ring Δ θ
local notation "B" => Canonical.Ring Δ φ
local notation "U" => linear Δ θ
local notation "W" => linear Δ φ

include rel nz in
theorem diag_positive_trace (t : B →ₗ[ℝ] ℝ) (ht : PositiveTrace Δ φ t)
    (pos : ∀ i, 0<c i) : PositiveTrace Δ θ
      (t.comp (diagRingEquiv Δ θ φ c rel nz).toLinearMap) := by
  let e := diagRingEquiv Δ θ φ c rel nz
  have grade (i : ℕ) : (U^i).map e.toLinearMap = W^i := diag_grade Δ θ φ c rel nz i
  have map_mem (i : ℕ) {a : A} (ha : a∈U^i) : e a∈W^i := by
    rw [← grade]
    exact ⟨a,ha,rfl⟩
  have map_one : (U).map e.toLinearMap = W := diag_linear Δ θ φ c rel nz
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi a ha ann
    apply e.injective
    rw [map_zero]
    apply ht.1.lower i hi _ (map_mem i ha)
    intro v hv
    rw [← map_one] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    change e u * e a=0
    rw [← map_mul,ann u hu,map_zero]
  · intro a ha zero
    apply e.injective
    rw [map_zero]
    exact ht.1.top _ (map_mem d ha) zero
  · intro i hi a ha
    exact ht.1.low i hi _ (map_mem i ha)
  · intro f
    change 0<t (diagRingHom Δ θ φ c rel (square Δ θ f.val))
    rw [diag_square,map_smul,smul_eq_mul]
    exact mul_pos (Finset.prod_pos fun i _=>pos i) (ht.2 f)

#print axioms diag_positive_trace
end KiwiLean.R420.Wall

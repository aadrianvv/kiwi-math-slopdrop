import KiwiLean.R420.CircuitFlipCatalogue
import KiwiLean.R420.CircuitGhostTrace
import KiwiLean.R420.WallHVector

/-! # The real Hilbert-vector jump, including insertion and deletion

The actual two face rings need not have the same variable type. Sum the
face polynomial of each in the common ambient finite set, where the
proved circuit exchange applies. Pulling that sum back to the physical
face set preserves every weight, so its coefficients are the actual
homogeneous ring dimensions, not only a formal face-count prediction. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {d : ℕ}

omit [Fintype V] in
theorem reindexed_face_coefficient {θ : Fin d→W→ℝ} {Δ : Complex W}
    {tr : Canonical.Ring Δ θ→ₗ[ℝ] ℝ} (f : W↪V) (B : Finset (Finset V))
    (table : ∀S,S∈B ↔ sideFace f Δ S) (shell : Shell Δ d)
    (ip : Interpolates Δ θ) (trace : PositiveTrace Δ θ tr) (j : ℕ) :
    (∑S∈B,(Polynomial.X : Polynomial ℤ)^S.card*(1-Polynomial.X)^(d-S.card)).coeff j =
       (finrank ℝ (linear Δ θ ^ j : Submodule ℝ _) : ℤ) := by
  classical
  have eq : B=(faces Δ).image (Finset.map f) := by
    ext S
    rw [table,Finset.mem_image]
    constructor
    · rintro ⟨all,face⟩
      refine ⟨Anchored.activePart f S,mem_faces.mpr face,?_⟩
      ext k
      rw [Finset.mem_map]
      exact ⟨fun ⟨a,hs,e⟩=>e ▸ Anchored.mem_activePart.mp hs,
        fun hs=>by obtain ⟨a,rfl⟩ := all k hs; exact ⟨a,Anchored.mem_activePart.mpr hs,rfl⟩⟩
    rintro ⟨T,face,rfl⟩
    have same : Anchored.activePart f (T.map f)=T := by
      ext y
      simp only [Anchored.mem_activePart,Finset.mem_map]
      exact ⟨fun ⟨a,ha,eq⟩=>f.injective eq ▸ ha,fun h=>⟨y,h,rfl⟩⟩
    refine ⟨fun j hj=>?_,by rw [same];exact mem_faces.mp face⟩
    obtain ⟨z,_,e⟩ := Finset.mem_map.mp hj
    exact ⟨z,e⟩
  rw [eq,Finset.sum_image (fun _ _ _ _ eq=>Finset.map_injective f eq)]
  simp only [Finset.card_map]
  exact face_ring_coefficient shell ip trace j

omit [Fintype V] in
theorem reindexed_hilbert_jump {θ : Fin d→W→ℝ} {φ : Fin d→U→ℝ}
    {Δ : Complex W} {Γ : Complex U} {tr : Canonical.Ring Δ θ→ₗ[ℝ] ℝ}
    {τ : Canonical.Ring Γ φ→ₗ[ℝ] ℝ}
    (f : W↪V) (g : U↪V) (B G : Finset (Finset V))
    (table : ∀S,S∈B ↔ sideFace f Δ S) (other : ∀S,S∈G ↔ sideFace g Γ S)
    (shell : Shell Δ d) (shell' : Shell Γ d) (ip : Interpolates Δ θ) (iq : Interpolates Γ φ)
    (trace : PositiveTrace Δ θ tr) (trace' : PositiveTrace Γ φ τ)
    {C D M : Finset V} (DC : D⊆C) (MC : M⊆C)
    (size : C.card=d+1) (le : D.card ≤ M.card)
    (gain : G\B=(C.powerset.filter (fun S=>D⊆S)).erase C)
    (loss : B\G=(C.powerset.filter (fun S=>M⊆S)).erase C) (j : ℕ) :
    finrank ℝ (linear Γ φ ^ j : Submodule ℝ _) =
      finrank ℝ (linear Δ θ ^ j : Submodule ℝ _) + if D.card≤j ∧ j<M.card then 1 else 0 := by
  have eq := face_flip_step DC MC size le G B gain loss (j:=j)
  rw [reindexed_face_coefficient g G other shell' iq trace',reindexed_face_coefficient f B table shell ip trace] at eq
  split_ifs at eq ⊢ <;> omega

#print axioms reindexed_hilbert_jump
end KiwiLean.R420.Wall

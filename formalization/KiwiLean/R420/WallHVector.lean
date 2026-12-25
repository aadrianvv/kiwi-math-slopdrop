import KiwiLean.R420.ShellBasis
import KiwiLean.R420.ShellFaceWeight

/-! The integer face polynomial of the actual finite simplicial complex
has coefficients equal to its homogeneous face-ring dimensions. Across
a circuit flip, these dimensions change by one on the predicted interval. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V]

def faces (Δ : Complex V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter Δ.face

omit [DecidableEq V] in
theorem mem_faces {Δ : Complex V} {T : Finset V} : T∈faces Δ ↔ Δ.face T := by
  classical
  simp [faces]

variable {d : ℕ} {Δ Γ : Complex V}
    {θ : Fin d → V → ℝ} {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ}

theorem face_ring_coefficient (S : Shell Δ d) (ip : Interpolates Δ θ)
    (t : PositiveTrace Δ θ tr) (j : ℕ) :
    (∑ T ∈ faces Δ, (Polynomial.X : Polynomial ℤ)^T.card*
      (1-Polynomial.X)^(d-T.card)).coeff j =
      (finrank ℝ (linear Δ θ ^ j : Submodule ℝ _) : ℤ) := by
  classical
  let F : Finset (Facet Δ d) := Finset.univ
  have cov (T : Finset V) : T ∈ faces Δ ↔
      ∃ i∈F, S.R i⊆T ∧ T⊆i.val := by
    rw [mem_faces]
    constructor
    · intro h
      obtain ⟨i,a,b⟩ := S.cover T h
      exact ⟨i,Finset.mem_univ _,a,b⟩
    · rintro ⟨i,_,_,b⟩
      exact Δ.down b i.property.1
  have uniq (T : Finset V) (i j : Facet Δ d) (_ : i∈F) (_ : j∈F)
      (a : S.R i⊆T) (b : T⊆i.val) (c : S.R j⊆T) (e : T⊆j.val) : i=j :=
    S.unique (a.trans e) (c.trans b)
  have hc := shell_coefficient F (faces Δ) d j (fun s => s.val) S.R
    (fun s _ => S.sub s) (fun s _ => s.property.2) cov uniq
  change _ = ((S.level j).card : ℤ) at hc
  rw [S.level_card ip t] at hc
  exact hc

theorem face_ring_flip (S : Shell Δ d) (T : Shell Γ d)
    (ip : Interpolates Δ θ) (iq : Interpolates Γ θ)
    (t : PositiveTrace Δ θ tr) {τ : Canonical.Ring Γ θ →ₗ[ℝ] ℝ}
    (u : PositiveTrace Γ θ τ)
    {A D M : Finset V} (hD : D⊆A) (hM : M⊆A)
    (size : A.card=d+1) (le : D.card ≤ M.card)
    (gain : faces Γ\faces Δ = (A.powerset.filter (fun T => D⊆T)).erase A)
    (loss : faces Δ\faces Γ = (A.powerset.filter (fun T => M⊆T)).erase A)
    (j : ℕ) :
    finrank ℝ (linear Γ θ ^ j : Submodule ℝ _) =
      finrank ℝ (linear Δ θ ^ j : Submodule ℝ _) +
        if D.card ≤ j ∧ j<M.card then 1 else 0 := by
  have eq := face_flip_step hD hM size le (faces Γ) (faces Δ) gain loss (j:=j)
  rw [face_ring_coefficient T iq u,face_ring_coefficient S ip t] at eq
  split_ifs at eq ⊢ <;> omega

#print axioms face_ring_flip
end KiwiLean.R420.Wall

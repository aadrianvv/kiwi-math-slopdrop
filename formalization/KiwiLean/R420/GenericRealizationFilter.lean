import KiwiLean.R420.RetainSubface
import KiwiLean.R420.AffineRankOpen

/-! The exact full-spark realizations of one polytopal boundary are
dense at every centered full-rank realization of that same boundary.
The resulting nontrivial neighborhood filter supplies the limit input
without treating abstract genericity as an axiom. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Matrix Filter Topology Set
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}

def GenericRealization (Δ : Complex V) (M : Fin d → V → ℝ) : Prop :=
  (∀ f : Fin d ↪ V, (faceMatrix M f).det ≠ 0) ∧
  Centered M ∧ Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 M))) ∧
  finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 M)))=d+1

theorem generic_realization_closure (Δ : Complex V) (M : Fin d → V → ℝ)
    (center : Centered M) (rank : finrank ℝ (Submodule.span ℝ (Set.range M))=d)
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 M))))
    (interp : Interpolates Δ M) (cover : ∀ S, Δ.face S → ∃ F, S⊆F ∧ Δ.face F ∧ F.card=d) :
    M ∈ closure {N : Fin d → V → ℝ | GenericRealization Δ N} := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have dim (S) (hs : Δ.face S) : S.card ≤ d := by
    obtain ⟨F,sub,_,c⟩ := cover S hs
    exact (Finset.card_le_card sub).trans c.le
  have simple := boundary_simple_basis Δ M center boundary interp dim
  let W : Set (Fin d → V → ℝ) := {N | N∈U ∧ Centered N ∧
    Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 N))) ∧
    finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 N)))=d+1}
  have hw : W ∈ 𝓝 M := by
    filter_upwards [hU,boundary_table_open Δ M center rank boundary interp cover,
      affine_rank_open M center rank] with N hN hB hR using ⟨hN,hB.1,hB.2,hR.2⟩
  obtain ⟨N,hN,hs,_⟩ := generic_table_approximation M rank center simple W hw
  exact ⟨N,hN.1,hs,hN.2⟩

theorem generic_realization_filter (Δ : Complex V) (M : Fin d → V → ℝ)
    (center : Centered M) (rank : finrank ℝ (Submodule.span ℝ (Set.range M))=d)
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 M))))
    (interp : Interpolates Δ M) (cover : ∀ S, Δ.face S → ∃ F, S⊆F ∧ Δ.face F ∧ F.card=d) :
    NeBot (𝓝[{N : Fin d → V → ℝ | GenericRealization Δ N}] M) :=
  mem_closure_iff_nhdsWithin_neBot.mp (generic_realization_closure Δ M center rank boundary interp cover)

#print axioms generic_realization_filter
end KiwiLean.R420.Wall

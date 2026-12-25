import KiwiLean.R420.CircuitTraceResidue
import KiwiLean.R420.CircuitGhostAnchor
import KiwiLean.R420.CircuitFlipCatalogue

/-! # The correctly oriented residue for two actual neighboring chambers

All positive physical quotients on the two true face tables satisfy the
evaluation formula. The calibration facet, the exceptional tested facet,
its orientation, its disappearance, and all their degrees are derived.
The neighborhood works uniformly for the physical vertex reindexings and
for the choice of positive trace in either quotient.
-/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial Filter
open scoped Topology
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {t b c : V→ℝ} {w : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t
local notation "M" => MvPolynomial V ℝ

theorem physical_trace_flip (R : DualPivot.RowFrame H d) (size : C.card=d+1)
    (circ : NormalizedRelation θ C w c) (sing : N) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀z : N,z≠sing → (DualPivot.active t z.val).card=d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0) (dir : 0<value c b) :
    ∀ᶠ h : ℝ in 𝓝 0, 0<h → ∀ (f : W↪V) (g : U↪V) (Δ : Complex W) (Γ : Complex U)
      (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ),
      PositiveTrace Δ (rowOn θ f) tr → PositiveTrace Γ (rowOn θ g) τ →
      (∀S,sideFace f Δ S ↔ DualPivot.basisFace R (t+h • b) S) →
      (∀S,sideFace g Γ S ↔ DualPivot.basisFace R (t+h • (-b)) S) →
      ∃ α μ : ℝ,0<α ∧ 0<(-1:ℝ)^(DualPivot.minusPart C c).card*μ ∧
        ∀p : M,p.IsHomogeneous d → ambientTrace f.injective Δ tr p-
          α*ambientTrace g.injective Γ τ p=μ*aeval c p := by
  classical
  filter_upwards [DualPivot.eventual_exterior R size circ sing tightC simple b,
    DualPivot.eventual_exterior R size circ sing tightC simple (-b),
    DualPivot.actual_face_exchange R size circ sing tightC simple dir] with h left right switched
  intro hp f g Δ Γ tr τ pt pu fl fr
  obtain ⟨x,nx⟩ := exterior_anchor sing tightC ⟨w,circ.center⟩ positive center
  obtain ⟨x₀,x₁⟩ := (DualPivot.geometric_exterior R sing tightC simple left right).1 x nx
  obtain ⟨α,μ,cp,traces⟩ := ghost_trace_residue f.injective g.injective Δ Γ tr τ R size circ
    sing x nx tightC simple center left right fl fr
    (physical_anchor f.injective Δ tr pt ((fl _).mpr x₀) (simple x nx))
    (physical_anchor g.injective Γ τ pu ((fr _).mpr x₁) (simple x nx))
  have card : (C.erase w).card=d := by have := Finset.card_erase_add_one circ.center; omega
  have ng : C.erase w≠C := by intro e;have := congrArg Finset.card e;omega
  have sub : DualPivot.minusPart C c⊆C.erase w := by
    intro j hj
    obtain ⟨jc,jneg⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun e=>by rw [e,circ.one] at jneg;norm_num at jneg,jc⟩
  have belongs : C.erase w∈ (DualPivot.rawFaces R (t+h • b))\(DualPivot.rawFaces R (t+h • (-b))) := by
    rw [(switched hp).1]
    exact Finset.mem_erase.mpr ⟨ng,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),sub⟩⟩
  obtain ⟨has,not⟩ := Finset.mem_sdiff.mp belongs
  have h₀ := (fl _).mpr ((DualPivot.mem_rawFaces _ _ _).mp has)
  have h₁ : ¬sideFace g Γ (C.erase w) := fun face=>not ((DualPivot.mem_rawFaces _ _ _).mpr ((fr _).mp face))
  have zero := ambient_dead g.injective Γ τ h₁ 1
  rw [mul_one] at zero
  exact ⟨α,μ,cp,residue_orientation circ (R.circuit_delete size) size _ _ α μ traces
    (physical_anchor f.injective Δ tr pt h₀ card) zero,traces⟩

#print axioms physical_trace_flip
end KiwiLean.R420.Wall

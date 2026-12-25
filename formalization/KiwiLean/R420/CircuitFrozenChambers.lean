import KiwiLean.R420.CircuitArrangement
import KiwiLean.R420.CircuitChamberComplex

/-! # A punctured half-neighborhood has one fixed physical chamber

The sign of each singular pivot on one fixed ray is constant for all
positive parameters, not merely eventually for an individual facet.
Thus all phases close to the crossing share exactly the same ambient
face list. At a nonsingular parameter the actual variable set is
recovered from its singleton faces; the physical complex can be held
fixed while the bilinear pairing varies continuously. -/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {θ : Fin d→V→ℝ}
    {C : Finset V} {c t b : V→ℝ} {w : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes H t

theorem frozen_faces (R : RowFrame H d) (size : C.card=d+1)
    (circ : Wall.NormalizedRelation θ C w c) (sing : N) (tightC : active t sing.val=C)
    (simple : ∀z : N,z≠sing → (active t z.val).card=d) (b : V→ℝ) :
    ∃ B : Finset (Finset V),∀ᶠ h : ℝ in 𝓝 0,0<h → ∀S,basisFace R (t+h • b) S ↔ S∈B := by
  classical
  let T (F : Bases V d) := (∃z : N,z≠sing ∧ F.val=active t z.val) ∨
    ∃j∈C,F.val=C.erase j ∧ 0≤Wall.value c b/c j
  let B := Finset.univ.filter (fun S : Finset V=>∃F : Bases V d,T F ∧ S⊆F.val)
  refine ⟨B,?_⟩
  filter_upwards [chamber_at_circuit R size circ sing tightC simple b] with h both
  intro hp S
  have bf (F : Bases V d) : Feasible (t+h • b) (R.row F (t+h • b)) ↔ T F := by
    rw [both]
    apply or_congr_right
    constructor
    · rintro ⟨j,jc,eq,q⟩
      exact ⟨j,jc,eq,nonneg_of_mul_nonneg_right q hp⟩
    rintro ⟨j,jc,eq,q⟩
    exact ⟨j,jc,eq,mul_nonneg hp.le q⟩
  simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨F,ok,sub⟩
  · exact ⟨F,(bf F).mp ok,sub⟩
  exact ⟨F,(bf F).mpr ok,sub⟩

omit [DecidableEq V] in
theorem contact_singleton (R : RowFrame H d)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (simple : ∀z : N,(active t z.val).card=d) (j : V) :
    Contact H t j ↔ basisFace R t {j} := by
  rw [node_face R simple]
  constructor
  · rintro ⟨x,ok,eq⟩
    obtain ⟨z,sub⟩ := extend_to_node center x ok
    exact ⟨z,Finset.singleton_subset_iff.mpr (sub (mem_active.mpr eq))⟩
  rintro ⟨z,sub⟩
  exact ⟨z.val,z.property.1,mem_active.mp (Finset.singleton_subset_iff.mp sub)⟩

omit [DecidableEq V] in
theorem simple_away (dim : finrank ℝ H=d)
    (unused : ∀ Q : Wall.FullCircuits V d,¬∃ x : H,∀j∈Q.val,x.val j=t j) (z : N) :
    (active t z.val).card=d := by
  have low := enough_tight z dim
  by_contra neq
  have many : d+1≤(active t z.val).card := by omega
  obtain ⟨F,sub,card⟩ := Finset.exists_subset_card_eq many
  exact unused ⟨F,card⟩ ⟨z.val,fun _ hj=>mem_active.mp (sub hj)⟩

#print axioms frozen_faces
#print axioms contact_singleton
#print axioms simple_away
end KiwiLean.R420.DualPivot

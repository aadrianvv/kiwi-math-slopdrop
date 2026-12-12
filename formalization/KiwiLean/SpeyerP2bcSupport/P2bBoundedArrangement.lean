module

public import KiwiLean.SpeyerP2bcSupport.P2bEulerArrangement

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

variable {n : ℕ} {L : Type*} [Fintype L]

noncomputable def arrangementProfile (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (p : XSpace n) :
    L→CellSign :=
  fun k=>signAt (ℓ k p-b k)

def BoundedProfiles (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (K : Set (XSpace n)) :=
  {s : L→CellSign // (arrangementRegion ℓ b s).Nonempty ∧ arrangementRegion ℓ b s⊆K}

instance finiteBoundedProfiles (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (K : Set (XSpace n)) :
    Finite (BoundedProfiles ℓ b K) := by unfold BoundedProfiles; infer_instance

omit [Fintype L] in
theorem arrangementProfile_eq_on (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (s : L→CellSign) {p : XSpace n}
    (hp : p∈arrangementRegion ℓ b s) : arrangementProfile ℓ b p=s :=
  funext hp

noncomputable def boundedProfileChart (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (K : Set (XSpace n))
    (hK : eulerBounded K) (s : BoundedProfiles ℓ b K) : EulerChart n :=
  (arrangement_region_chart ℓ b s.val s.property.1 (fun i=>
    ⟨(hK i).1.mono (image_mono s.property.2),(hK i).2.mono (image_mono s.property.2)⟩)).choose

theorem boundedProfileChart_exact (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (K : Set (XSpace n))
    (hK : eulerBounded K) (s : BoundedProfiles ℓ b K) :
    (boundedProfileChart ℓ b K hK s).carrier=arrangementRegion ℓ b s.val :=
  (arrangement_region_chart ℓ b s.val s.property.1 (fun i=>
    ⟨(hK i).1.mono (image_mono s.property.2),(hK i).2.mono (image_mono s.property.2)⟩)).choose_spec

theorem boundedProfileChart_partition (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (K : Set (XSpace n))
    (hK : eulerBounded K)
    (hprof : ∀ p∈K, arrangementRegion ℓ b (arrangementProfile ℓ b p)⊆K) (p : XSpace n) :
    p∈K ↔ ∃! s : BoundedProfiles ℓ b K, p∈(boundedProfileChart ℓ b K hK s).carrier := by
  constructor
  · intro hp
    let s : BoundedProfiles ℓ b K := ⟨arrangementProfile ℓ b p,⟨p,fun _=>rfl⟩,hprof p hp⟩
    refine ⟨s,?_ ,fun t ht=>?_⟩
    · change p∈(boundedProfileChart ℓ b K hK s).carrier
      rw [boundedProfileChart_exact]; exact fun _=>rfl
    · change p∈(boundedProfileChart ℓ b K hK t).carrier at ht
      rw [boundedProfileChart_exact] at ht
      exact Subtype.ext (arrangementProfile_eq_on ℓ b _ ht).symm
  · rintro ⟨s,hs,_⟩
    rw [boundedProfileChart_exact] at hs
    exact s.property.2 hs

#print axioms boundedProfileChart_partition
end KiwiLean.Speyer.Structure.Cells

module

public import KiwiLean.S0714.Block
public import KiwiLean.S0714.Upper

@[expose] public section

namespace KiwiLean.S0714

open Elem Relation

noncomputable section

def RankedOrder.comap {V W : Type} (r : RankedOrder W) (f : V → W)
    (hf : Function.Injective f) : RankedOrder V :=
  letI := r.order
  RankedOrder.ofInjective (fun v => r.toFun (f v)) (r.injective.comp hf)

def DimensionLe {V : Type} (rel : V → V → Prop) (d : ℕ) : Prop :=
  ∃ k ≤ d, HasRealizer rel k

def BlockDimensionLe (V : Type) [PartialOrder V] (d : ℕ) : Prop :=
  ∀ B : Set V, IsBlock (SimpleGraph.hasse V) B →
    DimensionLe (fun a b : B => a.val ≤ b.val) d

noncomputable def baseIndex {d N : ℕ} {B : Set (Elem (Grid d N))}
    (_hB : ∀ a ∈ B, ∃ w, a = base w) (a : B) : Grid d N :=
  index a.val

theorem base_baseIndex {d N : ℕ} {B : Set (Elem (Grid d N))}
    (hB : ∀ a ∈ B, ∃ w, a = base w) (a : B) :
    base (baseIndex hB a) = a.val := by
  obtain ⟨w, hw⟩ := hB a.val a.property
  change base (index a.val) = a.val
  rw [hw]
  rfl

theorem baseIndex_injective {d N : ℕ} {B : Set (Elem (Grid d N))}
    (hB : ∀ a ∈ B, ∃ w, a = base w) : Function.Injective (baseIndex hB) := by
  intro a b hab
  apply Subtype.ext
  calc
    a.val = base (baseIndex hB a) := (base_baseIndex hB a).symm
    _ = base (baseIndex hB b) := congrArg base hab
    _ = b.val := base_baseIndex hB b

theorem baseIndex_le_iff {d N : ℕ} {B : Set (Elem (Grid d N))}
    (hB : ∀ a ∈ B, ∃ w, a = base w) (a b : B) :
    baseIndex hB a ≤ baseIndex hB b ↔ a.val ≤ b.val := by
  change base (baseIndex hB a) ≤ base (baseIndex hB b) ↔ a.val ≤ b.val
  rw [base_baseIndex, base_baseIndex]

noncomputable def baseBlockOrder {d N : ℕ} {B : Set (Elem (Grid d N))}
    (hB : ∀ a ∈ B, ∃ w, a = base w) (i : Fin d) : RankedOrder B :=
  (gridOrder d N i).comap (baseIndex hB) (baseIndex_injective hB)

theorem baseBlockRealizer {d N : ℕ} {B : Set (Elem (Grid d N))}
    (hB : ∀ a ∈ B, ∃ w, a = base w) :
    IsRealizer (fun a b : B => a.val ≤ b.val) (baseBlockOrder hB) := by
  constructor
  · intro i a b hab
    exact (gridRealizer d N).1 i _ _ ((baseIndex_le_iff hB a b).mpr hab)
  · intro a b hab
    apply (baseIndex_le_iff hB a b).mp
    apply (gridRealizer d N).2
    intro i
    exact hab i

end

end KiwiLean.S0714

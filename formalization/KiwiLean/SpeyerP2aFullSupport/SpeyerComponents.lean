module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerConnectedMinorExact

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

def circuitRel (M : Matroid E) (x y : M.E) : Prop :=
  x = y ∨ ∃ C, M.IsCircuit C ∧ x.val∈C ∧ y.val∈C

def circuitSetoid (M : Matroid E) : Setoid M.E where
  r := circuitRel M
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro x y h
      rcases h with rfl | ⟨C,hC,hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨C,hC,hy,hx⟩
    trans := by
      intro x y z hxy hyz
      rcases hxy with rfl | ⟨C,hC,hx,hy⟩
      · exact hyz
      rcases hyz with rfl | ⟨D,hD,hy',hz⟩
      · exact Or.inr ⟨C,hC,hx,hy⟩
      · exact Or.inr (circuit_join hC hD hx hz ⟨y.val,hy,hy'⟩) }

noncomputable def circuitComponentCount (M : Matroid E) : ℕ :=
  Nat.card (Quotient (circuitSetoid M))

theorem connected_component_count_one (M : Matroid E) (hM : CircuitConnected M)
    (hne : M.E.Nonempty) : circuitComponentCount M = 1 := by
  let Q := Quotient (circuitSetoid M)
  let a : M.E := ⟨hne.choose,hne.choose_spec⟩
  let : Nonempty Q := ⟨Quotient.mk _ a⟩
  have : Subsingleton Q := by
    constructor
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rename_i x y
    apply Quotient.sound
    by_cases H : x=y
    · exact Or.inl H
    · exact Or.inr (hM x.val x.property y.val y.property (fun e => H (Subtype.ext e)))
  exact Nat.card_unique

theorem component_restrict_connected (M : Matroid E) (q : Quotient (circuitSetoid M)) :
    let S : Set E := {x | ∃ hx : x∈M.E, Quotient.mk (circuitSetoid M) ⟨x,hx⟩=q}
    CircuitConnected (M ↾ S) := by
  intro S
  have HS : S ⊆ M.E := fun _ h => h.choose
  intro x hx y hy hxy
  rw [restrict_ground_eq] at hx hy
  obtain ⟨hx',Qx⟩ := hx
  obtain ⟨hy',Qy⟩ := hy
  have h := Quotient.exact (Qx.trans Qy.symm)
  rcases h with h | ⟨C,hC,hxC,hyC⟩
  · exact False.elim (hxy (congrArg Subtype.val h))
  have Cs : C⊆S := by
    intro z hz
    refine ⟨hC.subset_ground hz,?_⟩
    exact (Quotient.sound (Or.inr ⟨C,hC,hz,hxC⟩)).trans Qx
  exact ⟨C,(restrict_isCircuit_iff HS).mpr ⟨hC,Cs⟩,hxC,hyC⟩

#print axioms component_restrict_connected
end KiwiLean.Speyer.Structure

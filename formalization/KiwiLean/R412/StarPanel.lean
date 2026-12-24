import KiwiLean.R412.ExtensionCost
import KiwiLean.R412.RoomyStar
import KiwiLean.R412.AssignmentLoad

/-!
# R412: the static finite panel of one tag

Record the incident edge names and orientation, the set of actual
leaves and the two terminal extension flags. A bare segment has two
flags; in every other chart all extensions point away from the root.
The number of possible assignments counts every ordered leaf pair
and does not grow with the number of input vertices.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

structure Panel (c : B) where
  V : Type
  F : Type
  K : Type
  [edges : Fintype F]
  [leaves : Fintype K]
  [nonempty : Nonempty K]
  S : R.StarShape c V F
  o : V
  leaf : K ↪ V
  root : ∀ f, S.cut.side f o = false
  spans : S.cut.spans leaf
  back : F → Bool
  front : F → Bool
  pin : ∀ l, R.atlas.graph.src l = c → ∀ g, S.name g ≠ R.plan.long l →
    ∀ e, S.name e = R.plan.long l → ∀ f,
      (if S.cut.side f (S.cut.u e) then front f else back f) = false
  form : ((∀ f, back f = false) ∧ (∃ e, S.cut.u e = o) ∧
      ∀ i, ∃ f, S.cut.v f = leaf i ∧ front f = true) ∨
    (∃ e, S.cut.u e = o ∧ (∀ f, f = e) ∧ (∀ i, leaf i = S.cut.u e ∨ leaf i = S.cut.v e) ∧
      back e = true ∧ front e = true)

attribute [instance] Panel.edges Panel.leaves Panel.nonempty

namespace Panel

omit [Fintype X] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]

variable {R} {c : B} (P : R.Panel c)

abbrev Pick := {j : P.F × P.K × P.K //
  P.S.cut.side j.1 (P.leaf j.2.1) ≠ P.S.cut.side j.1 (P.leaf j.2.2)}

theorem edge_count : Fintype.card P.F ≤ Fintype.card E :=
  Fintype.card_le_of_injective _ P.S.name.injective

theorem leaf_count : Fintype.card P.K ≤ Fintype.card E + 1 := by
  have hh (i : P.K) : ∃ f : Option P.F, f.elim P.o P.S.cut.v = P.leaf i := by
    rcases P.form with ⟨_,_,h⟩|⟨e,he,_,h,_⟩
    · obtain ⟨f,hf,_⟩ := h i
      exact ⟨some f,hf⟩
    rcases h i with hi|hi
    · exact ⟨none,he.symm.trans hi.symm⟩
    exact ⟨some e,hi.symm⟩
  choose g hg using hh
  have hi : Function.Injective g := fun i j h =>
    P.leaf.injective ((hg i).symm.trans ((congrArg (fun u : Option P.F => u.elim P.o P.S.cut.v) h).trans (hg j)))
  exact (Fintype.card_le_of_injective _ hi).trans
    ((Fintype.card_option).trans_le (Nat.add_le_add_right P.edge_count _))

theorem pick_count : Fintype.card P.Pick ≤ Fintype.card E * (Fintype.card E+1)^2 := by
  apply (Fintype.card_le_of_injective _ (Subtype.val_injective : Function.Injective
    (Subtype.val : P.Pick → P.F × P.K × P.K))).trans
  rw [Fintype.card_prod,Fintype.card_prod,pow_two]
  exact Nat.mul_le_mul P.edge_count (Nat.mul_le_mul P.leaf_count P.leaf_count)

end Panel
end KiwiLean.R412.Routing.Scheme

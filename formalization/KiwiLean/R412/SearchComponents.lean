import KiwiLean.R412.SearchGraph

/-!
# R412: the observable component tags

A short component is specified in `ShortConnectivity` by invariance
under every colouring constant on short edges. For the finite numbered
shape we can compute this relation from all Boolean colourings of the
fixed host (no source-dependent enumeration). This gives an explicit
finite tag catalogue and maps every old vertex and private stub tip to
its component. The two inserted posts of a long edge retain separate
tags. This removes the use of noncomputable sets of propositions in the
observable tag layer. Source metric and LP steps remain separate.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape

variable {h : ℕ} (b : Shape h)

/-- The cut-invariance condition on one Boolean colouring. -/
def stableBool (f : b.V → Bool) : Bool :=
  (Executable.selected b.short).all fun e => f (b.2.2.1 e.val) == f (b.2.2.2.1 e.val)

theorem stableBool_iff (f : b.V → Bool) : b.stableBool f = true ↔
    ∀ e ∈ b.short, f (b.2.2.1 e) = f (b.2.2.2.1 e) := by
  rw [stableBool,List.all_eq_true]
  constructor
  · intro h e he
    exact beq_iff_eq.mp (h ⟨e,he⟩ (Executable.selected_complete _ _))
  · intro h e _
    exact beq_iff_eq.mpr (h e.val e.property)

/-- The enumeration depends only on the fixed host size. -/
def linkedBool (x y : b.V) : Bool :=
  (Executable.functions [false,true] b.1.val).all fun f => !b.stableBool f || (f x == f y)

/-- This proposition is the `Diagram.Linked` definition specialised to the
numbered endpoint tables. -/
def linked (x y : b.V) : Prop :=
  ∀ P : b.V → Prop, (∀ e ∈ b.short, P (b.2.2.1 e) ↔ P (b.2.2.2.1 e)) → (P x ↔ P y)

theorem linkedBool_iff (x y : b.V) : b.linkedBool x y = true ↔ b.linked x y := by
  rw [linkedBool,List.all_eq_true]
  constructor
  · intro h P hp
    classical
    let f : b.V → Bool := fun z => decide (P z)
    have hf : f ∈ Executable.functions [false,true] b.1.val :=
      Executable.functions_complete _ (by intro a; cases a <;> simp) _ f
    have hs : b.stableBool f = true := (b.stableBool_iff f).mpr fun e he => by
      change decide (P (b.2.2.1 e)) = decide (P (b.2.2.2.1 e))
      rw [propext (hp e he)]
    have hy := h f hf
    rw [hs] at hy
    simp only [Bool.not_true,Bool.false_or,beq_iff_eq] at hy
    change decide (P x) = decide (P y) at hy
    constructor <;> intro H
    · have he : decide (P x) = true := decide_eq_true H
      exact of_decide_eq_true (hy.symm.trans he)
    · have he : decide (P y) = true := decide_eq_true H
      exact of_decide_eq_true (hy.trans he)
  · intro h f _
    cases hs : b.stableBool f
    · simp
    have hh := (b.stableBool_iff f).mp hs
    have he := h (fun z => f z = true) (fun e he => by rw [hh e he])
    cases hx : f x <;> cases hy : f y <;> simp_all

private theorem linked_refl (x : b.V) : b.linked x x := fun _ _ => Iff.rfl
private theorem linked_symm {x y : b.V} (H : b.linked x y) : b.linked y x := fun P hp => (H P hp).symm
private theorem linked_trans {x y z : b.V} (H : b.linked x y) (K : b.linked y z) :
    b.linked x z := fun P hp => (H P hp).trans (K P hp)

/-- Executable canonical labels: the finite set of vertices in the component. -/
def componentsAt (x : b.V) : Finset b.V := univ.filter (fun y => b.linkedBool x y = true)

theorem mem_componentsAt (x y : b.V) : y ∈ b.componentsAt x ↔ b.linked x y := by
  simp [componentsAt,b.linkedBool_iff]

theorem componentsAt_eq (x y : b.V) : b.componentsAt x = b.componentsAt y ↔ b.linked x y := by
  constructor
  · intro he
    apply (b.mem_componentsAt x y).mp
    rw [he]
    exact (b.mem_componentsAt y y).mpr (b.linked_refl y)
  · intro he
    ext z
    rw [b.mem_componentsAt,b.mem_componentsAt]
    exact ⟨fun hz => b.linked_trans (b.linked_symm he) hz, fun hz => b.linked_trans he hz⟩

/-- Catalogue contains precisely one copy of each actual component. -/
def components : Finset (Finset b.V) := univ.image b.componentsAt

theorem components_bound : b.components.card ≤ b.1.val := by
  simpa [components] using (Finset.card_image_le (s := (univ : Finset b.V)) (f := b.componentsAt))

def paint (x : b.V) : ↥b.components := ⟨b.componentsAt x, mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem paint_eq (x y : b.V) : b.paint x = b.paint y ↔ b.linked x y := by
  rw [Subtype.ext_iff]
  exact b.componentsAt_eq x y

abbrev Palette := ↥b.components ⊕ (b.Outer × Bool)

/-- The label of a numbered owner node, counting old vertices and the
private pendant tip of each discarded edge in its original component. -/
def pegTag : b.Nodes → b.Palette
  | .inl (.inl v) => .inl (b.paint v)
  | .inl (.inr e) => .inl (b.paint (b.2.2.1 e.val))
  | .inr q => .inr q

theorem palette_bound : Fintype.card b.Palette ≤ 3*h := by
  have hv : b.components.card ≤ h := b.components_bound.trans (Nat.le_of_lt_succ b.1.isLt)
  have he : Fintype.card b.Outer ≤ h := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_fin]; exact Nat.le_of_lt_succ b.2.1.isLt)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  omega

#print axioms linkedBool_iff
#print axioms componentsAt_eq
#print axioms paint_eq
#print axioms palette_bound
end KiwiLean.R412.Routing.Diagram.Search.Shape

noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.ShapeOf
variable {V E : Type} [Fintype V] [Fintype E]
variable (src dst : E → V) (S T : Finset E) {h i : ℕ}
    (hv : Fintype.card V ≤ h) (he : Fintype.card E ≤ h) (hi : i ≤ h)

/-- The component labels are invariant under numbering; this is precisely
cut-invariance on the original diagram, with no geometric lengths. -/
theorem linked_original (x y : V) :
    (shape src dst S T hv he hi).linked (Fintype.equivFin V x) (Fintype.equivFin V y) ↔
    ∀ P : V → Prop, (∀ e ∈ S, P (src e) ↔ P (dst e)) → (P x ↔ P y) := by
  constructor
  · intro h P hp
    let Q : Fin (Fintype.card V) → Prop := P ∘ (Fintype.equivFin V).symm
    have hs : ∀ e ∈ (shape src dst S T hv he hi).short,
        Q ((shape src dst S T hv he hi).2.2.1 e) ↔
          Q ((shape src dst S T hv he hi).2.2.2.1 e) := by
      intro e he'
      obtain ⟨f,rfl⟩ := (Fintype.equivFin E).surjective e
      have hf := (masks src dst S T hv he hi f).1.mp he'
      rw [(incidence src dst S T hv he hi f).1,(incidence src dst S T hv he hi f).2]
      simpa [Q,Function.comp_apply] using hp f hf
    simpa [Q,Function.comp_apply] using h Q hs
  · intro h Q hq
    let P : V → Prop := Q ∘ (Fintype.equivFin V)
    have hp : ∀ e ∈ S, P (src e) ↔ P (dst e) := by
      intro e he'
      have hf := (masks src dst S T hv he hi e).1.mpr he'
      have hs := hq (Fintype.equivFin E e) hf
      rw [(incidence src dst S T hv he hi e).1,(incidence src dst S T hv he hi e).2] at hs
      exact hs
    exact h P hp

/-- Thus the computed component equality exactly represents equality of
old component names in the geometry witness. -/
theorem paint_original (x y : V) :
    (shape src dst S T hv he hi).paint (Fintype.equivFin V x) =
      (shape src dst S T hv he hi).paint (Fintype.equivFin V y) ↔
    ∀ P : V → Prop, (∀ e ∈ S, P (src e) ↔ P (dst e)) → (P x ↔ P y) := by
  exact (Shape.paint_eq (shape src dst S T hv he hi) (Fintype.equivFin V x) (Fintype.equivFin V y)).trans
    (linked_original src dst S T hv he hi x y)

#print axioms linked_original
#print axioms paint_original
end KiwiLean.R412.Routing.Diagram.Search.ShapeOf
end

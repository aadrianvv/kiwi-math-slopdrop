import KiwiLean.R412.ShortOwners
import KiwiLean.R412.HairTracks
import KiwiLean.R412.Tripling

/-!
# R412: the complete list of auxiliary vertices

Keep all rescaled old vertices (including added stub tips).
Each long edge also gets two private subdivision vertices at
the second and fourth sample. Those two use constant curves
to their own original graph samples.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

abbrev Long (S : Finset E) := {e : E // e ∉ S}
abbrev Pegs (H : Diagram V E) (w : E → ℝ) (S : Finset E) :=
  Tripling.Cluster (V ⊕ ↥(H.deleted w S)) (Long S)

namespace Posts

def cut : Bool → Fin 5
  | false => 1
  | true => 3

def throat (k : Fin 3) : Fin 5 := ⟨2*k.val,by omega⟩

theorem different (k : Fin 3) (b : Bool) : throat k ≠ cut b := by
  intro h
  have hh := congrArg Fin.val h
  cases b <;> simp [throat,cut] at hh
  omega

variable {h i : ℕ} {S : Finset E} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  {R : H.Readout O p F D}

variable {J : ℝ} (M : ∀ l : Long S, R.Marks l.val J)

def points (B : H.Bent O S h T (fun x => z (.inl x))) :
    H.Pegs O.length S → Z :=
  Sum.elim z fun a => (B.push F).send ((M a.1).mark (cut a.2))

structure Owners (B : H.Bent O S h T (fun x => z (.inl x))) where
  wire : ∀ a, Attachment (B.push F) (points M B a)
  visit : ∀ a, Spread.Touches H O p F S (H.home (H.deleted O.length S) a)
    (wire (.inl a)).owner
  joint : ∀ l b, (wire (.inr (l,b))).owner = (M l).mark (cut b)

theorem bundle [Fintype E] (U : H.Prepared O F D h i S T z B) (hc : H.Whole) :
    Nonempty (Owners M B) := by
  choose W hW using U.owner R.target hc
  let L : ∀ a, Attachment (B.push F) (points M B a)
    | .inl a => W a
    | .inr (l,b) => Attachment.fixedAt _ ((M l).mark (cut b))
  exact ⟨⟨L,hW,fun _ _ => rfl⟩⟩

theorem apart (l f : Long S) (k j : Fin 5) (hne : l ≠ f ∨ k ≠ j) :
    500*J < gd G ((M l).mark k) ((M f).mark j) := by
  by_cases he : l = f
  · subst f
    have hu := (M l).large
    have hp := R.positive
    rcases lt_or_gt_of_ne (hne.resolve_left (not_not.mpr rfl)) with h|h
    · linarith [(M l).apart k j h]
    rw [gd_sym]
    linarith [(M l).apart j k h]
  exact (M l).foreign (M f) (fun h => he (Subtype.ext h)) k j

theorem seams (l f : Tripling.Seam (Long S)) (hne : l ≠ f) :
    500*J < gd G ((M l.1).mark (throat l.2)) ((M f.1).mark (throat f.2)) := by
  apply apart
  by_cases h : l.1 = f.1
  · right
    intro ht
    have hh := congrArg Fin.val ht
    simp [throat] at hh
    exact hne (Prod.ext h (Fin.ext hh))
  exact .inl h

namespace Owners

variable {M} (W : Owners M B)

abbrev source := Hair.graph G (Hair.owners W.wire)
abbrev embedding := Hair.install W.wire

theorem clear [Fintype E] (hc : H.Whole) (l : Long S) (j : Fin 3)
    (a : H.Pegs O.length S) :
    500*J < gd G ((M l).mark (throat j)) (Hair.owners W.wire a) := by
  rcases a with a|⟨f,b⟩
  · exact (M l).avoid hc l.property _ (W.visit a)
  rw [Hair.owners,W.joint]
  exact apart _ _ _ _ _ (.inr (different _ _))

theorem far [Fintype E] (hc : H.Whole) (l : Long S) (j : Fin 3) (a : H.Pegs O.length S) :
    500*J < gd W.source (.inl ((M l).mark (throat j))) (.inr a) :=
  (W.clear hc l j a).trans_le (Hair.retract G (Hair.owners W.wire) R.connected
    (.inl ((M l).mark (throat j))) (.inr a))

end Owners
end Posts
end Diagram
end KiwiLean.R412.Routing

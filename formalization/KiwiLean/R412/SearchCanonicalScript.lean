import KiwiLean.R412.SearchChosenScript
import KiwiLean.R412.SearchOrderedDisplay
import KiwiLean.R412.SearchGuardReindex
import Mathlib.Data.List.NodupEquivFin

/-! A single bounded script simultaneously has every original selector in
the original order, its genuine active edge and coordinate, its ordinary
sharing bit, its protected sharing bit, and every cost-sign test. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Perturbation.Exact
open Bump.Exact Shifts.Exact
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

private def sameSlot (a b : Option ℚ) (r : ℚ) : Bool :=
  match a,b with
  | some t,some u => (⌊t/r⌋ == ⌊u/r⌋)
  | _,_ => false

private theorem slot_ite (bx by' : Bool) (x y r : ℚ) :
    (bx && by' && (⌊x/r⌋ == ⌊y/r⌋)) =
      sameSlot (if bx then some x else none) (if by' then some y else none) r := by
  cases bx <;> cases by' <;> rfl

theorem Name.SameDisplay.ordinary {N Q : Name X E} (h : N.SameDisplay Q)
    (S : Signals X E) (d : X → X → ℚ) {l M k : ℕ} (p : Paint X l M) (r : ℚ)
    (σ : Slots X E l M → Fin k) (x y : X) :
    N.sharing S d p r σ x y=Q.sharing S d p r σ x y := by
  have one (A : Name X E) : A.sharing S d p r σ x y =
      sameSlot (A.classify S d p σ x) (A.classify S d p σ y) r := slot_ite .. 
  rw [one N,one Q,h.determines,h.determines]

structure Name.SameTrialMenu (N Q : Name X E) : Prop where
  display : N.SameDisplay Q
  costs : ∀ S,(∀ f,0 ≤ (N.cuts S).cost f) ↔ (∀ f,0 ≤ (Q.cuts S).cost f)
  shield : ∀ (S : Signals X E) (aux : Finset X) (C : ℚ) (d : X → X → ℚ)
    (l M k : ℕ) (p : Paint X l M) (r : ℚ) (σ : Slots X E l M → Fin k) (x y : X),
    N.sharingSafe S aux C d p r σ x y=Q.sharingSafe S aux C d p r σ x y

end KiwiLean.R412.Perturbation.Exact
namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Perturbation Perturbation.Exact
variable {X J I B C L E : Type} [Fintype L] {R : Scheme X J I B L E} (D : R.Catalogue)
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype B] [Fintype C]
  [DecidableEq B] [DecidableEq C]

private theorem listed_order {A : Type} (ls : List A) {m : ℕ} (e : ls.length=m) :
    (List.finRange m).map (fun j => ls.get (j.cast e.symm))=ls := by
  subst m
  exact List.map_get_finRange ls

theorem compiled_script_exact (i : B ≃ C) (col : X → C) (hc : ∀ x,col x=i (R.atlas.tag x))
    (v : ℕ) (f : ∀ b,Fintype (D.panel b).V) (capV : ∀ b,@Fintype.card (D.panel b).V (f b) ≤ v) :
    let rows := (univ : Finset D.Pick).toList
    let m := Fintype.card E
    let cap := Fintype.card C*m*(m+1)^2
    ∃ (s : PanelForms.Script C E v m (m+1) cap) (u : Fin s.1.val ≃ D.Pick),
      s ∈ PanelForms.scripts C E v m (m+1) cap ∧ (List.finRange s.1.val).map u=rows ∧
        ∀ j,(PanelForms.selector s col j).SameTrialMenu (D.orderedName (u j)) := by
  intro rows m cap
  obtain ⟨s,hs,n,same⟩:=D.compiled_script i col hc v f capV
  let z := List.Nodup.getEquivOfForallMemList rows (nodup_toList _) (fun a => mem_toList.mpr (mem_univ a))
  let u := (finCongr n.symm).trans z
  refine ⟨s,u,hs,listed_order rows n,?_⟩
  intro j
  obtain ⟨_,i',k,t,hit⟩:=same (j.cast n.symm)
  exact ⟨PanelForms.display_read _ _ i' k t hit,PanelForms.costs_read _ _ i' k t hit,
    fun S aux C d l M k paint r σ x y => PanelForms.sharing_read _ _ hit S d paint σ aux C r x y⟩

#print axioms compiled_script_exact
#print axioms Name.SameDisplay.ordinary
end KiwiLean.R412.Routing.Scheme.Catalogue

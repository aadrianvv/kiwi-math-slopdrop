import KiwiLean.R412.SearchPanelLegal

/-! A true menu cannot be replaced by the union of all possible panels:
extra ownership or tie tests could reject its tapes. Instead enumerate
host-only *ordered finite scripts of legal forms*. One script reproduces
the entire original selector list, position-by-position, with multiplicity;
its only variable input is the recovered colour at each source point. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 3072
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Perturbation.Exact.PanelForms
variable {X E B A : Type} [Fintype E] [Fintype B] [DecidableEq B]

abbrev SafeForm (E : Type) (v e l : ℕ) := {s : Stock E v e l // staticLegal s.2.2.2}
abbrev Script (B E : Type) (v e l cap : ℕ) := Σ n : Fin (cap+1), Fin n.val → B × SafeForm E v e l

def scripts (B E : Type) [Fintype B] [Fintype E] (v e l cap : ℕ) : List (Script B E v e l cap) :=
  univ.toList

variable {v e l cap : ℕ}

def selector (p : Script B E v e l cap) (tag : X → B) (j : Fin p.1.val) : Name X E :=
  interpret (p.2 j).2.val.2.2.2 (fun x => decide (tag x=(p.2 j).1))

omit [Fintype E] [Fintype B] in
theorem selector_valid (p : Script B E v e l cap) (tag : X → B) (j : Fin p.1.val) :
    (selector p tag j).Legal := (independent _ _).mpr (p.2 j).2.property

/-- The order map in this statement is exactly Fin.cast, not an arbitrary
permutation. Repeated forms, empty panels and coinciding tags cause no loss. -/
theorem script_covers (rows : List A) (hn : rows.length ≤ cap) (N : A → Name X E)
    (colour : A → B) (tag : X → B) (htags : ∀ a, (N a).tag = fun x => decide (tag x=colour a))
    (vfin : ∀ a, Fintype (N a).V) (hv : ∀ a, @Fintype.card (N a).V (vfin a) ≤ v)
    (he : ∀ a, Fintype.card (N a).F ≤ e) (hl : ∀ a, Fintype.card (N a).K ≤ l)
    (ok : ∀ a, (N a).Legal) :
    ∃ p ∈ scripts B E v e l cap, ∃ len : rows.length=p.1.val,
      ∀ j : Fin rows.length, let a := rows.get j; let u := p.2 (Fin.cast len j)
        u.1=colour a ∧
          ∃ (i : (N a).V ≃ Fin u.2.val.1.val) (k : (N a).F ≃ Fin u.2.val.2.1.val)
            (t : (N a).K ≃ Fin u.2.val.2.2.1.val),
              read i k t u.2.val.2.2.2 (fun x => decide (tag x=u.1))=N a := by
  let sel (a : A) : B × SafeForm E v e l := by
    letI : Fintype (N a).V := vfin a
    let i := Fintype.equivFin (N a).V
    let k := Fintype.equivFin (N a).F
    let t := Fintype.equivFin (N a).K
    exact ⟨colour a,⟨⟨⟨_,Nat.lt_succ_of_le (hv a)⟩,⟨_,Nat.lt_succ_of_le (he a)⟩,
      ⟨_,Nat.lt_succ_of_le (hl a)⟩,pack (N a) i k t⟩,pack_legal _ (ok a) i k t⟩⟩
  let p : Script B E v e l cap := ⟨⟨rows.length,Nat.lt_succ_of_le hn⟩,fun j => sel (rows.get j)⟩
  refine ⟨p,mem_toList.mpr (mem_univ _),rfl,?_⟩
  intro j a u
  let _ : Fintype (N a).V := vfin a
  let i := Fintype.equivFin (N a).V
  let k := Fintype.equivFin (N a).F
  let t := Fintype.equivFin (N a).K
  refine ⟨rfl,i,k,t,?_⟩
  change read i k t (pack (N a) i k t) (fun x => decide (tag x=colour a))=N a
  rw [←htags]; exact read_pack _ i k t

#print axioms script_covers
#print axioms selector_valid
end KiwiLean.R412.Perturbation.Exact.PanelForms

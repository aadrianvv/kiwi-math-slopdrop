import KiwiLean.R412.SearchPanelScripts
import KiwiLean.R412.CatalogueMenu
import KiwiLean.R412.GuardNames

/-! Simultaneous fixed-host coverage for an actual star-selector catalogue.
The script has the original `univ.toList` selector order and therefore
adds no unrequested candidate which might disturb an equality or a tie.
The atlas colour may be numbered in a completely different alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 3072
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Perturbation Perturbation.Exact
variable {X J I B C L E : Type} [Fintype L] {R : Scheme X J I B L E} (D : R.Catalogue)
  [Fintype E] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

omit [DecidableEq B] in
private theorem pick_size : Fintype.card D.Pick ≤ Fintype.card B*Fintype.card E*(Fintype.card E+1)^2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _c : B, Fintype.card E*(Fintype.card E+1)^2 := sum_le_sum fun c _ => (D.panel c).pick_count
    _ = _ := by simp [mul_assoc]

def orderedName (p : D.Pick) := (D.panel p.1).nameQ p.2

omit [Fintype E] [Fintype B] in
theorem name_legal (p : D.Pick) : (D.orderedName p).Legal :=
  ⟨(D.panel p.1).S.name.injective,⟨(D.panel p.1).S.cut,rfl,rfl,rfl⟩,p.2.property⟩

variable (i : B ≃ C) (col : X → C) (hc : ∀ x, col x=i (R.atlas.tag x))
  (v : ℕ) (f : ∀ b, Fintype (D.panel b).V) (bound : ∀ b, @Fintype.card (D.panel b).V (f b) ≤ v)
include hc bound in
theorem compiled_script :
    let rows := (univ : Finset D.Pick).toList
    let m := Fintype.card E
    let cap := Fintype.card C*m*(m+1)^2
    ∃ p ∈ PanelForms.scripts C E v m (m+1) cap, ∃ len : rows.length=p.1.val,
      ∀ j : Fin rows.length, let a := rows.get j; let u := p.2 (Fin.cast len j)
        u.1=i a.1 ∧
          ∃ (I' : (D.orderedName a).V ≃ Fin u.2.val.1.val)
            (K' : (D.orderedName a).F ≃ Fin u.2.val.2.1.val)
            (T' : (D.orderedName a).K ≃ Fin u.2.val.2.2.1.val),
              PanelForms.read I' K' T' u.2.val.2.2.2 (fun x => decide (col x=u.1))=D.orderedName a := by
  intro rows m cap
  have hn : rows.length ≤ cap := by
    change (univ : Finset D.Pick).toList.length ≤ _
    rw [length_toList,card_univ]
    exact D.pick_size.trans_eq (by rw [Fintype.card_congr i])
  have tag (a : D.Pick) : (D.orderedName a).tag = fun x => decide (col x=i a.1) := by
    funext x
    change decide (R.atlas.tag x=a.1)=decide (col x=i a.1)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff,hc,i.injective.eq_iff]
  exact PanelForms.script_covers rows hn D.orderedName (fun a => i a.1) col tag (fun a => f a.1)
    (fun a => bound a.1) (fun a => (D.panel a.1).edge_count) (fun a => (D.panel a.1).leaf_count) D.name_legal

#print axioms compiled_script
end KiwiLean.R412.Routing.Scheme.Catalogue

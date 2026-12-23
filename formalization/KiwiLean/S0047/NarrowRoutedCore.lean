import KiwiLean.S0047.NarrowTableauLayout
import KiwiLean.S0047.NarrowPhysicalMargins
import KiwiLean.S0047.NarrowGeometricRouting
import KiwiLean.S0047.NarrowGatedAreaFamily
/-! Genuine doubly signed cyclic Specht multiplicity for the geometric narrow
criterion. No coefficient, tableau, matching, or network witness is an input. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open OAI.Saxl Slonim Finset
open scoped BigOperators Classical

theorem reindex_incidence {A B I:Type*} [Fintype A] [Fintype B] [DecidableEq I] (e:A≃B) (Q:B→Finset I) (i:I):
    (univ.filter (fun k=>i∈Q (e k))).card=(univ.filter (fun k=>i∈Q k)).card:=by
  simp only [card_filter]
  exact Equiv.sum_comp e (fun k=>if i∈Q k then (1:ℕ) else 0)

theorem reindex_fixed_count {A B:Type*} [Fintype A] [Fintype B] {d:ℕ} (e:A≃B) (Q:B→Finset (Fin d)) (i:Fin d):
    totalTopCount (fun k=>(Q (e k)).card) (fun k=>slotColor (Q (e k))) i=
       totalTopCount (fun k=>(Q k).card) (fun k=>slotColor (Q k)) i:=by
  rw [fixed_word_margin,fixed_word_margin];exact reindex_incidence e Q i

theorem transfer_integral_layout {m j k:ℕ} (μ:YoungDiagram) (t:Tableau (staircase m).card μ) (jp:2≤j)
    (fit:j+k+j=m) (width:j≤μ.rowLen 0) (height:j.choose 2<μ.colLen 0)
    (P:Fin (μ.colLen 0)→Finset (Fin j)) (Q:Fin (μ.colLen 0)→Finset (Fin k))
    (topcount:∀i,(univ.filter (fun c=>i∈P c)).card=m-i.val)
    (midcount:∀i,(univ.filter (fun c=>i∈Q c)).card=m-(j+i.val))
    (lim:∀c,(P c).card≤j-1) (load:∀c,(P c).card+(Q c).card=residualHeight μ j c):
    ∀p:Bool,HasSignedCyclic t p:=by
  let L:=μ.transpose.transpose.rowLens.length
  have E:L=μ.colLen 0:=by simp [L]
  let e:=finCongr E
  let Z:=fixedColors height (fun l=>revLabels (Q l))
  let F:=Z∘e
  let U:=P∘e
  let z:Fin (μ.colLen 0):=⟨0,by omega⟩
  let k₀:=e.symm z
  have Qsize(c):(revLabels (Q c)).card=(Q c).card:=by simp [revLabels]
  have totals(c):(F c).card+(U c).card=μ.transpose.transpose.rowLens.get c:=by
    have H:=physical_column_length μ width height P (fun l=>revLabels (Q l)) (fun l=>by rw [Qsize];exact load l) (e c)
    have G:μ.transpose.transpose.rowLens.get c=μ.rowLen c.val:=by
      have A:μ.transpose.transpose.rowLen c.val=μ.rowLen c.val:=congrArg (fun ν:YoungDiagram=>ν.rowLen c.val) μ.transpose_transpose
      exact (YoungDiagram.get_rowLens (μ:=μ.transpose.transpose) (i:=c.val) (h:=c.isLt)).trans A
    rw [G];exact H
  have avail(i:Fin j):Fin.castAdd k i∈F k₀:=by
    change Fin.castAdd k i∈fixedColors height (fun l=>revLabels (Q l)) (e (e.symm z))
    rw [e.apply_symm_apply,fixed_left]
    exact mem_filter.mpr ⟨mem_univ _,(bottomSlots_mem height i z).mpr (Or.inl rfl)⟩
  let eq₀:Fin (F k₀).card ≃ (F k₀):=((F k₀).orderIsoOfFin rfl).toEquiv
  let lo:Fin j↪Fin (F k₀).card:=
    ⟨fun i=>eq₀.symm ⟨Fin.castAdd k i,avail i⟩,by
     intro i l eq;apply Fin.ext
     exact congrArg (fun z:(F k₀)=>(z.val).val) (eq₀.symm.injective eq)⟩
  have small(i:Fin j):(slotColor (F k₀) (lo i)).val<j:=by
    have pp:slotColor (F k₀) (lo i)=Fin.castAdd k i:=congrArg Subtype.val (eq₀.apply_symm_apply ⟨Fin.castAdd k i,avail i⟩)
    rw [pp];exact i.isLt
  apply signed_tableau_layout (by omega:0<j) fit t F U totals (fun c=>by have H:=lim (e c);change (P (e c)).card<j;omega)
    (fun c=>(reindex_incidence e P c).trans (topcount c)) _ k₀ lo small
  intro c
  have H:=exact_physical_demand height fit Q midcount c
  change slotDemand (fun l=>(F l).card) (fun l=>slotColor (F l)) (fun p:Fin j=>m-p.val) c=c.val+1
  change slotDemand (fun l=>(Z l).card) (fun l=>slotColor (Z l)) (fun p:Fin j=>m-p.val) c=c.val+1 at H
  induction c using Fin.addCases with
  | left c=>
    simp only [slotDemand,Fin.addCases_left,Fin.val_castAdd] at H ⊢
    exact (reindex_fixed_count e Z c).trans H
  | right c=>simpa only [slotDemand,Fin.addCases_right] using H

theorem geometric_narrow_both {m j:ℕ} (μ:YoungDiagram) (t:Tableau (staircase m).card μ)
    (jp:2≤j) (fits:2*j≤m) (degree:μ.card=demandPrefix m m)
    (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (short:∀t:ℕ,0<t→t<j-1→t*m-t.choose 2≤∑c,min (residualHeight μ j c) t)
    (full:∀t:ℕ,j-1≤t→t≤m-j-1→(t+1)*m-(t+1).choose 2≤∑c,min (residualHeight μ j c) t):
    ∀p:Bool,HasSignedCyclic t p:=by
  obtain ⟨P,Q,A,B,H,C⟩:=actual_hook_routing μ jp fits degree width height short full
  exact transfer_integral_layout μ t jp (by omega:j+(m-2*j)+j=m) width height P Q A B H C

theorem sparse_narrow_both {m j:ℕ} (μ:YoungDiagram) (t:Tableau (staircase m).card μ)
    (jp:2≤j) (fits:2*j≤m) (degree:μ.card=demandPrefix m m)
    (width:j≤μ.rowLen 0) (height:j.choose 2+1≤μ.colLen 0)
    (hooks:j.choose 2≤m) (caps:∀c,residualHeight μ j c≤m-j-1)
    (few:(univ.filter (fun c=>j-1<residualHeight μ j c)).card≤j+1):
    ∀p:Bool,HasSignedCyclic t p:=by
  obtain ⟨P,Q,A,B,H,C⟩:=geometric_sparse_placement μ jp fits degree width height hooks caps few
  exact transfer_integral_layout μ t jp (by omega:j+(m-2*j)+j=m) width height P Q A B H C

#print axioms geometric_narrow_both
#print axioms sparse_narrow_both
end
end KiwiLean.S0047.NarrowGate

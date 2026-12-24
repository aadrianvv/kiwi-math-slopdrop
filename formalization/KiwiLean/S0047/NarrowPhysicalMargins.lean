import KiwiLean.S0047.NarrowHookPacking
import KiwiLean.S0047.NarrowOpenDot
/-! The global demand used by the alternating-column sum is exactly the
physical staircase tabloid content c↦c+1 at every letter, not just equinumerous. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset Slonim
open scoped Classical BigOperators

def revLabels {k:ℕ} (Q:Finset (Fin k)):Finset (Fin k):=Q.map Fin.revPerm.toEmbedding
theorem mem_revLabels {k:ℕ} (Q:Finset (Fin k)) (i:Fin k): i∈revLabels Q ↔ Fin.rev i∈Q:=by
  change _ ∈ Q.map _ ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨x,hx,e⟩;change Fin.rev x=i at e;rw [←e,Fin.rev_rev];exact hx
  · intro h;exact ⟨Fin.rev i,h,Fin.rev_rev i⟩

theorem fixed_word_margin {K:Type*} [Fintype K] {d:ℕ} (S:K→Finset (Fin d)) (c:Fin d):
    totalTopCount (fun k=>(S k).card) (fun k=>slotColor (S k)) c=(univ.filter (fun k=>c∈S k)).card:=by
  unfold totalTopCount;simp only [one_column];rw [Finset.card_filter]

theorem exact_physical_demand {j k H m:ℕ} (h:j.choose 2<H) (balance:j+k+j=m) (Q:Fin H→Finset (Fin k))
    (hQ:∀i,(univ.filter (fun c=>i∈Q c)).card=m-(j+i.val)) :
    let fixed:=fixedColors h (fun c=>revLabels (Q c))
    let a:=fun c=>(fixed c).card
    let f:=fun c=>slotColor (fixed c)
    ∀c:Fin (j+k+j),slotDemand a f (fun p:Fin j=>m-p.val) c=c.val+1:=by
  intro fixed a f c
  induction c using Fin.addCases with
  | left c=>
    simp only [slotDemand,Fin.addCases_left,Fin.val_castAdd]
    rw [show totalTopCount a f c=(univ.filter (fun l=>c∈fixed l)).card from fixed_word_margin fixed c]
    induction c using Fin.addCases with
    | left c=>
      simp only [fixed,fixed_left,Fin.val_castAdd];exact hookColors_margin h c
    | right c=>
      simp only [fixed,fixed_right,mem_revLabels,hQ,Fin.val_natAdd,Fin.val_rev]
      have :=c.isLt;omega
  | right c=>
    simp only [slotDemand,Fin.addCases_right,Fin.val_rev,Fin.val_natAdd]
    have :=c.isLt;omega

#print axioms exact_physical_demand
end
end KiwiLean.S0047.NarrowGate

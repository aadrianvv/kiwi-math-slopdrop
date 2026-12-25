import KiwiLean.R404.Dec25CorridorWiredPaint

/-! A paint oracle never has to decide whether a bank connects to
itself, nor whether a bank reaches the shoulder of a paint it already
touches. These potentially singular same-sample reads are removed
*identically*, even when the contacting bank contains just one site.
No positive area or Bernoulli lower bound for the intersection is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set
open scoped Classical

def physicalQuery {ι α:Type*}(rim:ι→α)(inc:α→ι→Prop)(j k:α):Prop:=
  j≠k ∧ ∀ i,rim i=k→¬inc j i

theorem oracle_congr_physical {ι α:Type*}{rim:ι→α}(inject:Function.Injective rim)
    {inc:α→ι→Prop}{obs other:α→α→Prop}
    (agree:∀ j k,physicalQuery rim inc j k → (obs j k↔other j k))
    {l:List ι}(unique:l.Nodup){j k:α}(ask:physicalQuery rim inc j k)
    (fresh:∀i∈l,j≠rim i ∧ k≠rim i):
    oracle rim inc obs l j k ↔ oracle rim inc other l j k:=by
  induction l generalizing j k with
  | nil => exact agree j k ask
  | cons i l ih =>
    obtain ⟨unused,tail⟩:=List.nodup_cons.mp unique
    have old:=ih tail ask (fun a h=>fresh a (List.mem_cons_of_mem _ h))
    have step {a:α}(ne:a≠rim i)(ns:∀h∈l,a≠rim h):
        (inc a i ∨ oracle rim inc obs l a (rim i)) ↔
          (inc a i ∨ oracle rim inc other l a (rim i)):=by
      by_cases touched:inc a i
      · simp [touched]
      apply or_congr Iff.rfl
      refine ih tail ⟨ne,?_⟩ (fun h hl=>⟨ns h hl,fun eq=>unused (inject eq ▸ hl)⟩)
      intro u eq
      exact inject eq ▸ touched
    have hd:=fresh i (List.mem_cons_self ..)
    exact or_congr old
      (and_congr (step hd.1 (fun a h=>(fresh a (List.mem_cons_of_mem _ h)).1))
        (step hd.2 (fun a h=>(fresh a (List.mem_cons_of_mem _ h)).2)))

theorem pruned_oracle_exact {ι:Type*}(C:ι→Set Site)(P Q W:Set Site)
    (con:∀i,∀x∈C i,∀y∈C i,Walk (C i) x y)(l:List ι)(unique:l.Nodup):
    let B:=GPSPlane.Cutoff.Moment.paintBank C P Q
    let inc:=fun j i=>(B j∩ C i).Nonempty
    across (filled C W l) P Q ↔ oracle Sum.inr inc
        (fun j k=>physicalQuery Sum.inr inc j k ∧ across W (B j) (B k)) l (.inl false) (.inl true):=by
  dsimp only
  apply (oracle_iff C (GPSPlane.Cutoff.Moment.paintBank C P Q) Sum.inr W con (fun _=>rfl) l (.inl false) (.inl true)).trans
  apply oracle_congr_physical (rim:=Sum.inr) Sum.inr_injective (fun j k h=>⟨fun a=>⟨h,a⟩,fun a=>a.2⟩) unique
  · constructor
    · intro eq
      exact Bool.false_ne_true (Sum.inl_injective eq)
    · intro i eq
      cases eq
  · intro i hi
    constructor <;> intro eq <;> cases eq

#print axioms oracle_congr_physical
#print axioms pruned_oracle_exact
end KiwiLean.R404.Triangular.RimRead
end


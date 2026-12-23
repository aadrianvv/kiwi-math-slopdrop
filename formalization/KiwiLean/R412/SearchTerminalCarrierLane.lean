import KiwiLean.R412.SearchTerminalCarrierDisplay
import KiwiLean.R412.SearchTerminalCarrierGreedy
import KiwiLean.R412.GreedyLane
import Mathlib.Data.List.Dedup

/-! Occupied-key bins and stable within-bin greedy itineraries commute
with the actual finite ordinal permutation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing
open Finset Perturbation.Exact
variable {X Y E E' : Type} [DecidableEq X] [DecidableEq Y] (i : X≃Y)
namespace Lane

def rename (T : Lane X) : Lane Y:=⟨T.rows.map i,T.key∘i.symm⟩

theorem rename_keys (T : Lane X) :
    ((T.rename i).rows.toFinset.image (T.rename i).key)=T.rows.toFinset.image T.key := by
  ext q
  simp only [rename,mem_image,List.mem_toFinset,List.mem_map,Function.comp_def]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,by simpa using h⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨i x,⟨x,hx,rfl⟩,by simp⟩

theorem rename_count (T : Lane X) : (T.rename i).count=T.count := by
  unfold count
  rw [rename_keys]

theorem rename_slot (T : Lane X) (k : ℕ) : (T.rename i).slot k=T.slot k := by
  simp only [slot,rename_count,rename_keys]

theorem rename_group (T : Lane X) (k : ℕ) :
    (T.rename i).group k=(T.group k).map i := by
  unfold group
  rw [rename_slot]
  simp [rename,List.dedup_map_of_injective i.injective,List.filter_map,Function.comp_def]

theorem rename_greedy (T : Lane X) (d : X→X→ℕ) :
    (T.rename i).greedy (Greedy.mappedDist i d)=(T.greedy d).map i := by
  unfold Lane.greedy Lane.order
  rw [rename_count]
  simp [rename_group,Greedy.order_map,List.map_flatten,List.map_map,Function.comp_def]

variable [Fintype X] [Fintype Y] [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] (j : E≃E')

theorem rename_ofDisplay (Z : Display X E) (r : List X) (U : ℚ) (e : E)
    (left right : X) (closed : Bool) :
    (ofDisplay Z r U e left right closed).rename i=
      ofDisplay (Carrier.display i j Z) (r.map i) U (j e) (i left) (i right) closed := by
  let R:=r.filter (Z.onEdge e)
  have RR : (r.map i).filter ((Carrier.display i j Z).onEdge (j e))=R.map i:=by
    simp [Carrier.display,Carrier.ports,R,List.filter_map,Function.comp_def]
  have F : (R.map i).toFinset=R.toFinset.map i.toEmbedding:=by
    ext x;obtain ⟨x,rfl⟩:=i.surjective x;simp
  have K : (R.map i).toFinset.sup (fun x=>⌊(Carrier.display i j Z).pos (j e) x/(4*U)⌋₊)=
      R.toFinset.sup (fun x=>⌊Z.pos e x/(4*U)⌋₊) := by
    rw [F,Finset.sup_map]
    simp [Carrier.display,Function.comp_def,R]
  unfold rename ofDisplay
  dsimp only
  rw [RR]
  change Lane.mk (R.map i) _ = Lane.mk (R.map i) _
  congr 1
  funext x
  obtain ⟨x,rfl⟩:=i.surjective x
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  rw [K]
  simp [Carrier.display,Function.comp_def,R]

#print axioms rename_greedy
#print axioms rename_ofDisplay
end Lane
end KiwiLean.R412.Routing

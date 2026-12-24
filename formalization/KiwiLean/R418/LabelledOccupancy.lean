import KiwiLean.R418.ActualOrbitExtension
import KiwiLean.R418.FinitePalette
import Mathlib.Data.Fintype.EquivFin

/-! True tuple orbits, with an independent ordering of their occupied
components. For a fixed position→component map, the component-list
orbit and the exterior local colours determine at most one marked tuple
orbit. This is the finite semidirect/twisted assembly step of (6); there
is no assumption of independent component automorphism groups. -/
namespace KiwiLean.R418
open Finset
variable {α β : Type*} (G : Subgroup (Equiv.Perm α)) (π : α→β)

noncomputable def occupiedLabels {n : ℕ} (u : Fin n ↪ α) : Finset β := by classical exact univ.image (π ∘ u)

private theorem mem_occupied {n : ℕ} (u : Fin n ↪ α) (j : Fin n) : π (u j)∈occupiedLabels π u := by
  classical exact mem_image_of_mem (π ∘ u) (mem_univ j)

/-- The extra marking is a bijection from k named slots onto the *true*
finite component support of the representative. Exactly k! markings
are available when that support has size k. -/
abbrev NamedOccupancy (n k : ℕ) := (o : TupleOrbits G α n) × (Fin k ≃ ↑(occupiedLabels π o.out))

noncomputable def namedLabel {n k : ℕ} (w : NamedOccupancy G π n k) : Fin k ↪ β :=
  w.2.toEmbedding.trans (Function.Embedding.subtype _)

noncomputable def positionLabel {n k : ℕ} (w : NamedOccupancy G π n k) (j : Fin n) : Fin k :=
  w.2.symm ⟨π (w.1.out j),mem_occupied π w.1.out j⟩

theorem named_position {n k : ℕ} (w : NamedOccupancy G π n k) (j : Fin n) :
    namedLabel G π w (positionLabel G π w j)=π (w.1.out j) := congrArg Subtype.val (w.2.apply_symm_apply _)

def occupancyFiberSize {n k : ℕ} (f : Fin n→Fin k) (i : Fin k) := Fintype.card {j // f j=i}

abbrev NamedOccupancyFiber {n k : ℕ} (f : Fin n→Fin k) := {w : NamedOccupancy G π n k // positionLabel G π w=f}

/-- Exact, specialized palettes can be obtained by `labelled_component_palette`;
`ρ` below is the true induced action on components in the application. -/
theorem labelled_occupancy_fiber_embed (ρ : G →* Equiv.Perm β)
    (commute : ∀ (g : G) x, π (g.val x)=ρ g (π x))
    (u : ℕ → ℕ) (palette : ∀ (c : β) m, ∃ col : PatchTuples {x | π x=c} m → Fin (u m),
      ∀ x y, col x=col y → ExteriorTupleTypeEq G {x | π x=c} x.val y.val)
    {n k : ℕ} (f : Fin n → Fin k) (onto : Function.Surjective f) :
    Nonempty (NamedOccupancyFiber G π f ↪ TupleOrbits ρ.range β k × ((i : Fin k) → Fin (u (occupancyFiberSize f i)))) := by
  classical
  let W := NamedOccupancyFiber G π f
  let O := TupleOrbits ρ.range β k
  let names (w : W) := namedLabel G π w.val
  let q (w : W) : O := Quotient.mk _ (names w)
  have align (w : W) : ∃ g : G, ∀ i, ρ g (names w i)=(q w).out i := by
    obtain ⟨h,hh⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel ρ.range (Fin k ↪ β)) (q w).out=Quotient.mk _ (names w) from (q w).out_eq)
    obtain ⟨g,eg⟩ := h.property
    exact ⟨g,fun i => (congrArg (fun p : Equiv.Perm β=>p (names w i)) eg).trans (DFunLike.congr_fun hh i)⟩
  choose a ha using align
  let m := occupancyFiberSize f
  let ix (i : Fin k) := (Fintype.equivFin {j : Fin n // f j=i}).symm
  let X (w : W) := w.val.1.out.trans (a w).val.toEmbedding
  have atc (w : W) (j : Fin n) : π (X w j)=(q w).out (f j) := by
    calc π (X w j)=ρ (a w) (π (w.val.1.out j)) := commute _ _
         _ = ρ (a w) (names w (positionLabel G π w.val j)) := congrArg (ρ (a w)) (named_position G π w.val j).symm
         _ = (q w).out (f j) := by rw [congrFun w.property j,ha]
  let row (w : W) (i : Fin k) : Fin (m i) ↪ α :=
    ((ix i).toEmbedding.trans (Function.Embedding.subtype (fun j => f j=i))).trans (X w)
  have atrow (w : W) (i : Fin k) (j : Fin (m i)) : π (row w i j)=(q w).out i :=
    (atc w (ix i j).val).trans (congrArg (q w).out (ix i j).property)
  choose col hcol using palette
  let key (w : W) : O × ((i : Fin k)→Fin (u (m i))) :=
    (q w,fun i=>col ((q w).out i) (m i) ⟨row w i,atrow w i⟩)
  refine ⟨⟨key,?_⟩⟩
  intro x y he
  have eqQ : q x=q y := congrArg Prod.fst he
  let C (i : Fin k) : Set α := {v | π v=(q x).out i}
  have dis (i j : Fin k) (ne : i≠j) : Disjoint (C i) (C j) := by
    apply Set.disjoint_left.mpr
    intro z h1 h2
    exact ne ((q x).out.injective (h1.symm.trans h2))
  have inX (i) (j) : row x i j∈C i := atrow x i j
  have inY (i) (j) : row y i j∈C i := by change π _=(q x).out _; rw [eqQ]; exact atrow y i j
  have loc (i) : ExteriorTupleTypeEq G (C i) (row x i) (row y i) := by
    apply hcol _ _ (⟨row x i,inX i⟩ : PatchTuples (C i) (m i)) ⟨row y i,inY i⟩
    have cc := congrFun (congrArg Prod.snd he) i
    change col ((q x).out i) (m i) ⟨row x i,atrow x i⟩ = col ((q y).out i) (m i) ⟨row y i,atrow y i⟩ at cc
    have alignColour (c d : β) (cd : c=d) (v : Fin (m i) ↪ α)
        (hc : ∀j, π (v j)=c) (hd : ∀j, π (v j)=d) :
        col c (m i) ⟨v,hc⟩=col d (m i) ⟨v,hd⟩ := by cases cd; rfl
    exact cc.trans (alignColour _ _ (congrArg (fun o : O=>o.out i) eqQ.symm) (row y i) (atrow y i) (inY i))
  obtain ⟨g,hg,hm⟩ := assemble_tuple_types G C dis m (fun i=>(row x i : Fin (m i)→α)) (fun i=>(row y i : Fin (m i)→α)) inX inY loc
  have global (j : Fin n) : g (X x j)=X y j := by
    let v : {j' : Fin n // f j'=f j} := ⟨j,rfl⟩
    have H := hm (f j) ((ix (f j)).symm v)
    change g (X x ((ix _ ((ix _).symm v)).val))=X y ((ix _ ((ix _).symm v)).val) at H
    simpa only [Equiv.apply_symm_apply] using H
  have eqO : x.val.1=y.val.1 := by
    let t : G := (a y)⁻¹*⟨g,hg⟩*(a x)
    have h : t • x.val.1.out=y.val.1.out := by
      ext j
      change (a y).val.symm (g ((a x).val (x.val.1.out j)))=y.val.1.out j
      exact (congrArg (a y).val.symm (global j)).trans ((a y).val.symm_apply_apply _)
    have rel : Quotient.mk (MulAction.orbitRel G (Fin n ↪ α)) y.val.1.out = Quotient.mk _ x.val.1.out := Quotient.sound ⟨t,h⟩
    exact x.val.1.out_eq.symm.trans (rel.symm.trans y.val.1.out_eq)
  rcases x with ⟨⟨xo,xe⟩,xok⟩
  rcases y with ⟨⟨yo,ye⟩,yok⟩
  change xo=yo at eqO
  subst yo
  have equalNames : xe=ye := by
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := onto i
    apply Subtype.ext
    calc (xe (f j)).val = π (xo.out j) := by
           change namedLabel G π ⟨xo,xe⟩ (f j)=_
           rw [←congrFun xok j]; exact named_position G π ⟨xo,xe⟩ j
         _ = (ye (f j)).val := by
           change _=namedLabel G π ⟨xo,ye⟩ (f j)
           rw [←congrFun yok j]; exact (named_position G π ⟨xo,ye⟩ j).symm
  subst ye; rfl

#print axioms labelled_occupancy_fiber_embed
end KiwiLean.R418

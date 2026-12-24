import KiwiLean.P25b.Omissions

/-! R408 §3. A path is described by a permutation and boundedly many
omitted cells. Move its omissions off a finite target by changing the
bottom coordinates in the residual. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
open scoped Pointwise
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {S T X : Set α} {O : Finset (Set α)}
    {F E D : Finset α} {e d : α → α} {p : Equiv.Perm α}

structure Record (G : GroupOn α) (F E : Finset α) (S : Set α) (d : α → α)
    (p : Equiv.Perm α) (O : Finset (Set α)) : Prop where
  mem : p ∈ G
  pack : Pack G O
  clear : (E : Set α) ⊆ ClearOf O
  meet : ∀ X ∈ O, ∃ z ∈ X, p z ∈ F
  agree : Agree (strong G F) (S ∩ ClearOf O) p d

theorem Record.bound (r : Record G F E S d p O) : O.card ≤ F.card := by
  apply (r.pack.card (D := F.map p.symm.toEmbedding) ?_).trans (card_map ..).le
  intro X hx
  obtain ⟨z,hz,h⟩ := r.meet _ hx
  exact ⟨z,mem_map.mpr ⟨_,h,p.symm_apply_apply _⟩,hz⟩

theorem Record.prepare [Countable α] (r : Record G F E S d p O)
    (laws : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ)
    (st : Stable (strong G E) S) (lift : Lifts (strong G E) (strong G F) S d)
    (W : Finset α) : ∃ q P, Record G F E S d q P ∧ (W : Set α) ⊆ ClearOf P := by
  classical
  obtain ⟨g,hg,move⟩ := r.pack.avoid laws cl o r.clear W
  have gE := residual_le (cl.fix _) hg
  let f : G := ⟨g⁻¹,G.inv_mem gE.1⟩
  let P := O.image (fun X => f.val '' X)
  have iff (z : α) : z ∈ ClearOf P ↔ g z ∈ ClearOf O := by
    constructor
    · intro hz Y hy k
      exact hz _ (mem_image_of_mem (fun X => f.val '' X) hy)
        ⟨g z,k,g.symm_apply_apply _⟩
    intro hz Y hy
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hy
    rintro ⟨y,h,rfl⟩
    exact hz _ hu ((g.apply_symm_apply y).symm ▸ h)
  have names : (E : Set α) ⊆ ClearOf P := by
    intro z hz
    rw [iff,gE.2 z hz]
    exact r.clear hz
  refine ⟨p*g,P,⟨G.mul_mem r.mem gE.1,r.pack.move laws f,names,?_,?_⟩,
    fun z hz => (iff z).mpr (move hz)⟩
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz,h⟩ := r.meet X hx
    refine ⟨g.symm z,⟨z,hz,rfl⟩,?_⟩
    change p (g (g.symm z)) ∈ F
    rwa [g.apply_symm_apply]
  have target : Set.MapsTo g (S ∩ ClearOf P) (S ∩ ClearOf O) :=
    fun z hz => ⟨st g hg _ hz.1,(iff z).mp hz.2⟩
  have change : Agree (strong G E) (S ∩ ClearOf P) id g :=
    fun _ _ => ⟨g,hg,fun _ _ => rfl⟩
  exact (r.agree.input target).trans (lift.map change (fun _ hz => hz.1)
    (fun _ hz => (target hz).1)).symm

/-- Move a tuple clear of one additional cell, retaining all prior
avoidances by holding a suitable collection of names fixed. -/
theorem Pack.extra [Countable α] (laws : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ)
    (fresh : X ∉ O) (r : Pack G (insert X O)) (out : (D : Set α) ⊆ Xᶜ)
    (V : Finset α) (v : (V : Set α) ⊆ ClearOf O) :
    ∃ g ∈ strong G D, Set.MapsTo g V (ClearOf (insert X O)) := by
  classical
  have names (Y : O) := r.names Y.val (mem_insert_of_mem Y.property) X (mem_insert_self ..)
    (fun e => fresh (e ▸ Y.property))
  choose B stable avoid using (show ∀ Y : O,
    ∃ U : Finset α, Stable (guard G U) Y.val ∧ (U : Set α) ⊆ Xᶜ from names)
  let T := D ∪ univ.biUnion B
  have clear : (T : Set α) ⊆ Xᶜ := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact out h
    obtain ⟨Y,_,k⟩ := mem_biUnion.mp h
    exact avoid Y k
  obtain ⟨g,hg,off⟩ := (r.holes X (mem_insert_self ..)).avoid laws cl o clear V
  have le : guard G T ≤ guard G D :=
    fun _ h => ⟨h.1,fun t ht => h.2 t (mem_union_left _ ht)⟩
  refine ⟨g,residual_mono (cl.fix _) le hg,?_⟩
  intro z hz Y hy
  rcases mem_insert.mp hy with rfl|k
  · exact off hz
  have h := residual_le (cl.fix _) hg
  let i : O := ⟨Y,k⟩
  apply (stable i).compl g _ _ (v hz Y k)
  exact ⟨h.1,fun t ht => h.2 t (mem_union_right _
    (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩))⟩

theorem discard [Countable α] (laws : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ)
    (fresh : X ∉ O) (r : Pack G (insert X O)) (out : (D : Set α) ⊆ Xᶜ)
    (hp : p ∈ G) (miss : ∀ z ∈ X, p z ∉ F)
    (st : Stable (strong G D) T) (lift : Lifts (strong G D) (strong G F) T d)
    (ok : Agree (strong G F) (T ∩ ClearOf (insert X O)) p d) :
    Agree (strong G F) (T ∩ ClearOf O) p d := by
  classical
  let E := D ∪ F.map p.symm.toEmbedding
  have clear : (E : Set α) ⊆ Xᶜ := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact out h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact fun k => miss _ k (by simpa using hy)
  intro V hv
  obtain ⟨g,hg,move⟩ := Pack.extra laws cl o fresh r clear V (fun _ h => (hv h).2)
  have gd : g ∈ strong G D :=
    residual_mono (K := guard G E) (G := guard G D) (cl.fix _)
      (fun _ h => ⟨h.1,fun z hz => h.2 z (mem_union_left _ hz)⟩) hg
  have gp : p*g*p⁻¹ ∈ strong G F := by
    apply residual_conj (cl.fix _) p _ hg
    intro f hf
    refine ⟨G.mul_mem (G.mul_mem hp hf.1) (G.inv_mem hp),?_⟩
    intro z hz
    change p (f (p.symm z)) = z
    rw [hf.2 (p.symm z) (mem_union_right _ (mem_map_of_mem p.symm.toEmbedding hz)),p.apply_symm_apply]
  have inside : Set.MapsTo g (↑V : Set α) T := fun _ h => st g gd _ (hv h).1
  obtain ⟨u,hu,w⟩ := lift V (fun _ h => (hv h).1) g gd inside
  obtain ⟨f,hf,a⟩ := ok (V.image g) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨inside hx,move hx⟩)
  refine ⟨u⁻¹*f*(p*g*p⁻¹),Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.inv_mem _ hu) hf) gp,?_⟩
  intro z hz
  change u.symm (f (p (g (p.symm (p z))))) = _
  rw [p.symm_apply_apply,u.symm_apply_eq,w z hz]
  exact a _ (mem_image_of_mem g hz)

#print axioms Record.prepare
#print axioms discard
end KiwiLean.P25b

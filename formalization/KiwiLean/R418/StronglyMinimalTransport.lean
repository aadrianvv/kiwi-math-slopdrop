import KiwiLean.R418.StronglyMinimalOrbitGeometry

/-! Equivariant finite-base algebraicity and an arbitrary finite sample of pairwise
independent genuine generic points. All witnesses live in the original action. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

theorem fixes_base_map (D : Finset α) (g h:G) (move:Fixes G D h) :
    Fixes G (D.map g.val.toEmbedding) (g*h*g⁻¹) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
  change g.val (h.val (g.val.symm (g.val x)))=g.val x
  rw [g.val.symm_apply_apply,move x hx]

theorem over_map (D : Finset α) (g:G) (x:α) :
    over G (D.map g.val.toEmbedding) (g.val x)=g.val '' over G D x := by
  ext y
  constructor
  · rintro ⟨h,fh,e⟩
    refine ⟨g.val.symm y,⟨g⁻¹*h*g,?_,congrArg g.val.symm e⟩,g.val.apply_symm_apply _⟩
    intro b hb
    have s := fh (g.val b) (mem_map_of_mem g.val.toEmbedding hb)
    exact g.val.symm_apply_eq.mpr s
  · rintro ⟨v,⟨h,fh,rfl⟩,rfl⟩
    refine ⟨g*h*g⁻¹,fixes_base_map G D g h fh,?_⟩
    change g.val (h.val (g.val.symm (g.val x)))=g.val (h.val x); rw [g.val.symm_apply_apply]

theorem alg_map (D : Finset α) (g:G) (x:α) :
    Alg G (D.map g.val.toEmbedding) (g.val x) ↔ Alg G D x := by
  unfold Alg; rw [over_map]; exact Set.finite_image_iff g.val.injective.injOn

theorem map_fixed (D : Finset α) (g:G) (fg:Fixes G D g) : D.map g.val.toEmbedding=D := by
  ext x
  constructor
  · rintro h; obtain ⟨a,ha,e⟩ := mem_map.mp h; have eq : a=x := (fg a ha).symm.trans e; exact eq ▸ ha
  · intro hx; exact mem_map.mpr ⟨x,hx,fg x hx⟩

theorem alg_transport_one [DecidableEq α] (D : Finset α) (g:G) (fg:Fixes G D g) (a x:α) :
    Alg G (insert (g.val a) D) (g.val x) ↔ Alg G (insert a D) x := by
  have t := alg_map G (insert a D) g x
  simpa only [Finset.map_insert,Equiv.toEmbedding_apply,map_fixed G D g fg] using t

theorem alg_transport_two [DecidableEq α] (D : Finset α) (g:G) (fg:Fixes G D g) (a b x:α) :
    Alg G (insert (g.val a) (insert (g.val b) D)) (g.val x) ↔ Alg G (insert a (insert b D)) x := by
  have t := alg_map G (insert a (insert b D)) g x
  simpa only [Finset.map_insert,Equiv.toEmbedding_apply,map_fixed G D g fg] using t

/-- Arbitrarily many generic row positions that remain pairwise independent over D.
The reverse inequality when inserting a fresh row is genuine exchange. -/
theorem generic_rows [Infinite α] [DecidableEq α] (sm:OneGenericOrbit G) (D:Finset α) (m:ℕ) :
    ∃r:Fin m→α,(∀i,¬Alg G D (r i)) ∧ ∀i j,i≠j→¬Alg G (insert (r i) D) (r j) := by
  classical
  have build (n:ℕ) : ∃S:Finset α,S.card=n ∧ (∀x∈S,¬Alg G D x) ∧
      ∀x∈S,∀y∈S,x≠y→¬Alg G (insert x D) y := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,sz,generic,ind⟩ := ih
      let E := (finite_algebraic_closure G sm D).toFinset∪S.biUnion (fun x=>(finite_algebraic_closure G sm (insert x D)).toFinset)
      obtain ⟨t,off⟩ := E.finite_toSet.infinite_compl.nonempty
      have gt : ¬Alg G D t := fun h=>off (mem_union_left _ ((finite_algebraic_closure G sm D).mem_toFinset.mpr h))
      have rel (x) (hx:x∈S) : ¬Alg G (insert x D) t := fun a=>off (mem_union_right _ (mem_biUnion.mpr
        ⟨x,hx,(finite_algebraic_closure G sm (insert x D)).mem_toFinset.mpr a⟩))
      have nt : t∉S := fun tS=>rel t tS (alg_base G (mem_insert_self _ _))
      refine ⟨insert t S,(card_insert_of_notMem nt).trans (congrArg (·+1) sz),?_,?_⟩
      · intro x hx; rcases mem_insert.mp hx with rfl|hs; exact gt; exact generic x hs
      · intro x hx y hy ne
        rcases mem_insert.mp hx with rfl|hs <;> rcases mem_insert.mp hy with rfl|hs'
        · exact (ne rfl).elim
        · exact fun a=>rel y hs' (alg_exchange G sm D _ y (generic y hs') a)
        · exact rel x hs
        · exact ind x hs y hs' ne
  obtain ⟨S,sz,free,ind⟩ := build m
  let e : Fin m≃S := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  exact ⟨fun i=>(e i).val,fun i=>free _ (e i).property,fun i j ne=>ind _ (e i).property _ (e j).property
    (fun h=>ne (e.injective (Subtype.ext h)))⟩

#print axioms alg_transport_two
#print axioms generic_rows
end KiwiLean.R418.StronglyMinimalAction

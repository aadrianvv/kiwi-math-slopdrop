import KiwiLean.R418.TrueSetDecorations

/-! The global §8 twisting comparison, for any equivariant partition
with the supplied *local* exterior bounds. The single embedding preserves
total size exactly. No assumption on growth, on a global decoration
count, or on independent lifts of component motions is made. -/
namespace KiwiLean.R418.OccupiedSetPattern
open Finset MulAction
variable {α β : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

private abbrev X (G : Subgroup (Equiv.Perm α)) := (n : ℕ) × SetOrbits G α n
private noncomputable def data (x : X G) : Finset α := x.2.out.val
private abbrev B (ρ : G→*Equiv.Perm β) := DecorationGraph.Orbits ρ.range ℕ

private noncomputable def base (π : α→β) (ρ : G→*Equiv.Perm β) (x : X G) : B ρ := Quotient.mk _ (shape π (data x))

private theorem original_eq {x y : X G} (g : G) (eq : (data y).map g.val.toEmbedding=data x) : x=y := by
  obtain ⟨n,a⟩ := x
  obtain ⟨l,b⟩ := y
  have n_eq : l=n := by
    calc l = (data ⟨l,b⟩).card := b.out.property.symm
         _ = ((data ⟨l,b⟩).map g.val.toEmbedding).card := (Finset.card_map _).symm
         _ = (data ⟨n,a⟩).card := congrArg Finset.card eq
         _ = n := a.out.property
  subst l
  change b.out.val.map g.val.toEmbedding=a.out.val at eq
  apply congrArg (Sigma.mk n)
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := by
         apply Quotient.sound
         refine ⟨g,Subtype.ext ?_⟩
         ext z
         rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset,←eq,Finset.mem_map]
         rfl
       _ = b := b.out_eq

private noncomputable def align (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) (x : {o : X G //base π ρ o=q}) :
    {g : G // shape π ((data x.val).map g.val.toEmbedding)=q.out} := by
  have eq : Quotient.mk (orbitRel ρ.range (DecorationGraph β ℕ)) q.out=Quotient.mk _ (shape π (data x.val)) :=
    q.out_eq.trans x.property.symm
  apply Classical.choice
  obtain ⟨g,hg⟩ := Quotient.exact eq
  obtain ⟨h,hh⟩ := g.property
  exact ⟨⟨h,by rw [←shape_translate π ρ commute,hh];exact hg⟩⟩

private abbrev Twisted (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→ExteriorSetPalette G (C π i) (m i)) _ (twists π ρ commute r).action)

private abbrev Untwisted (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→Fin (K (m i))) _ (ordinary ρ K r).action)

private noncomputable def injectedFibre (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) : {x : X G //base π ρ x=q} ↪ Twisted π ρ commute q.out := by
  classical
  letI := (twists π ρ commute q.out).action
  let a := align π ρ commute q
  let U (x : {o : X G //base π ρ o=q}) := (data x.val).map (a x).val.val.toEmbedding
  let code (x : {o : X G //base π ρ o=q}) : Twisted π ρ commute q.out := Quotient.mk _ (colours G π (U x) (a x).property)
  refine ⟨code,?_⟩
  intro x y he
  obtain ⟨g,hg⟩ := Quotient.exact he
  have cm : colours G π ((U y).map g.val.val.toEmbedding) (fixes_shape π ρ commute g (a y).property)=
      colours G π (U x) (a x).property :=
    (colours_translate π ρ commute g (U y) (a y).property).symm.trans hg
  obtain ⟨k,hk⟩ := match_colours π _ _ _ _ cm
  let f : G := (a x).val⁻¹*k*g.val*(a y).val
  apply Subtype.ext
  apply original_eq f
  have step := congrArg (fun s : Finset α=>s.map (a x).val.val.symm.toEmbedding) hk
  change (((((data y.val).map (a y).val.val.toEmbedding).map g.val.val.toEmbedding).map k.val.toEmbedding).map (a x).val.val.symm.toEmbedding)=
    (((data x.val).map (a x).val.val.toEmbedding).map (a x).val.val.symm.toEmbedding) at step
  simp only [Finset.map_map] at step
  have back : (a x).val.val.toEmbedding.trans (a x).val.val.symm.toEmbedding=Function.Embedding.refl α :=
    Function.Embedding.ext (fun v=>(a x).val.val.symm_apply_apply v)
  rw [back,Finset.map_refl] at step
  exact step

private noncomputable def stripTwist (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (K : ℕ→ℕ) (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j)) (r : DecorationGraph β ℕ) :
    Twisted π ρ commute r ↪ Untwisted ρ K r :=
  actual_stabilizer_palette_embedding (stabilizerOf ρ r).subtype (sites ρ r) (C π) m
    (fun g i=>cell_image π ρ commute g.val i.val.1) (fun _ _=>rfl) K (fun i=>emb i.val.1 (m i))

private noncomputable def joinPaint (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) :
    ((q : B ρ)× Untwisted ρ K q.out) ↪ DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K) := by
  let code (p : (q : B ρ)× Untwisted ρ K q.out) : DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K) :=
    Quotient.mk _ (paint p.1.out p.2.out)
  refine ⟨code,?_⟩
  rintro ⟨q,a⟩ ⟨p,b⟩ he
  obtain ⟨f,hf⟩ := Quotient.exact he
  obtain ⟨g,hg⟩ := paint_lift ρ b.out a.out f.property hf
  have key : q=p := by
    calc q = Quotient.mk _ q.out := q.out_eq.symm
         _ = Quotient.mk _ p.out := Quotient.sound ⟨ρ.rangeRestrict g,paint_shape_move b.out a.out _ hg⟩
         _ = p := p.out_eq
  subst p
  apply congrArg (Sigma.mk q)
  obtain ⟨h,hh⟩ := same_paint ρ q.out K b.out a.out hg
  let := (ordinary ρ K q.out).action
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := Quotient.sound ⟨h,hh⟩
       _ = b := b.out_eq

/-- The true n-set orbits inject simultaneously into the closed
quotient's ordinary decoration orbits with the right weight, despite
the arbitrary local labellings used only in the Burnside upper bound. -/
theorem setOrbit_decoration_embedding (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (K : ℕ→ℕ)
    (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j)) :
    ∃E : ((n : ℕ)× SetOrbits G α n) ↪ DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K),
      ∀x,DecorationGraph.orbitWt (finiteAgreementClosure ρ.range) (fun t : Tag K=>t.1+1) (E x)=x.1 := by
  classical
  let F (q : B ρ) := (injectedFibre π ρ commute q).trans (stripTwist π ρ commute K emb q.out)
  let code := (Equiv.sigmaFiberEquiv (base π ρ)).symm.toEmbedding.trans
    ((Function.Embedding.refl (B ρ)).sigmaMap (β':=fun q : B ρ=>Untwisted ρ K q.out) F)
  refine ⟨code.trans (joinPaint ρ K),?_⟩
  intro x
  change (paint (code x).1.out (code x).2.out).wt (fun t=>t.1+1)=x.1
  rw [paint_wt,DecorationGraph.wt_out]
  exact (shape_weight π (data x)).trans x.2.out.property

#print axioms setOrbit_decoration_embedding
end KiwiLean.R418.OccupiedSetPattern

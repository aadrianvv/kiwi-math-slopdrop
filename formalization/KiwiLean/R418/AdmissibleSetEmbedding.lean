import KiwiLean.R418.AdmissibleSetPalettes

/-! Simultaneous weight-preserving embedding for the actual admissible orbit family.
Only the occupied admissible fibres need finite local budgets. -/
namespace KiwiLean.R418.AdmissibleSets
open Finset MulAction OccupiedSetPattern
variable {α β : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {π : α→β} (P : AdmissibleSets G π)

private noncomputable def plainData (x : (n : ℕ)×SetOrbits G α n) := x.2.out.val
abbrev X := {x : (n : ℕ)×SetOrbits G α n // P.ok (plainData x)}
private noncomputable def data (x : X P) := plainData x.val
private abbrev B (ρ : G→*Equiv.Perm β) := DecorationGraph.Orbits ρ.range ℕ
private noncomputable def base (ρ : G→*Equiv.Perm β) (x : X P) : B ρ := Quotient.mk _ (shape π (data P x))

private theorem plain_eq {x y : ((n : ℕ) × SetOrbits G α n)} (g : G) (eq : (plainData (G:=G) y).map g.val.toEmbedding=plainData (G:=G) x) : x=y := by
  obtain ⟨n,a⟩ := x
  obtain ⟨l,b⟩ := y
  have n_eq : l=n := by
    calc l = (plainData (G:=G) ⟨l,b⟩).card := b.out.property.symm
         _ = ((plainData (G:=G) ⟨l,b⟩).map g.val.toEmbedding).card := (Finset.card_map _).symm
         _ = (plainData (G:=G) ⟨n,a⟩).card := congrArg Finset.card eq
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

private noncomputable def align (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) (x : {o : X P //base P ρ o=q}) :
    {g : G // shape π ((data P x.val).map g.val.toEmbedding)=q.out} := by
  have eq : Quotient.mk (orbitRel ρ.range (DecorationGraph β ℕ)) q.out=Quotient.mk _ (shape π (data P x.val)) :=
    q.out_eq.trans x.property.symm
  apply Classical.choice
  obtain ⟨g,hg⟩ := Quotient.exact eq
  obtain ⟨h,hh⟩ := g.property
  exact ⟨⟨h,by rw [←shape_translate π ρ commute,hh];exact hg⟩⟩

private abbrev Twisted (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→P.Palette (C π i) (m i)) _ (P.twistsAt ρ commute r).action)
private abbrev Untwisted (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→Fin (K (m i))) _ (ordinary ρ K r).action)

private noncomputable def injectedFibre (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) : {x : X P //base P ρ x=q} ↪ Twisted P ρ commute q.out := by
  classical
  letI := (P.twistsAt ρ commute q.out).action
  let a := align P ρ commute q
  let U (x : {o : X P //base P ρ o=q}) := (data P x.val).map (a x).val.val.toEmbedding
  have ok (x) : P.ok (U x) := P.translate (a x).val _ x.val.property
  let code (x : {o : X P //base P ρ o=q}) : Twisted P ρ commute q.out := Quotient.mk _ (P.coloursAt (U x) (a x).property (ok x))
  refine ⟨code,?_⟩
  intro x y he
  obtain ⟨g,hg⟩ := Quotient.exact he
  have cm := (P.coloursAt_translate ρ commute g (U y) (a y).property (ok y)).symm.trans hg
  obtain ⟨k,hk⟩ := match_colours π _ _ _ _ (funext (fun i=>congrArg Subtype.val (congrFun cm i)))
  let f : G := (a x).val⁻¹*k*g.val*(a y).val
  apply Subtype.ext
  apply Subtype.ext
  apply plain_eq f
  have step := congrArg (fun s : Finset α=>s.map (a x).val.val.symm.toEmbedding) hk
  change (((((data P y.val).map (a y).val.val.toEmbedding).map g.val.val.toEmbedding).map k.val.toEmbedding).map (a x).val.val.symm.toEmbedding)=
    (((data P x.val).map (a x).val.val.toEmbedding).map (a x).val.val.symm.toEmbedding) at step
  simp only [Finset.map_map] at step
  have back : (a x).val.val.toEmbedding.trans (a x).val.val.symm.toEmbedding=Function.Embedding.refl α :=
    Function.Embedding.ext (fun v=>(a x).val.val.symm_apply_apply v)
  rw [back,Finset.map_refl] at step
  exact step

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

/-- Actual admissible n-set orbits across all n embed weight-preservingly into
the closure's ordinary decoration orbits. This version applies to weighted graph inflations. -/
theorem actual_embedding (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (K : ℕ→ℕ) (emb : ∀c j,P.Palette (cells π c) j↪Fin (K j)) :
    ∃E : X P ↪ DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K),
      ∀x,DecorationGraph.orbitWt (finiteAgreementClosure ρ.range) (fun t : Tag K=>t.1+1) (E x)=x.val.1 := by
  classical
  let F (q : B ρ) : {x : X P //base P ρ x=q} ↪ Untwisted ρ K q.out :=
    (injectedFibre P ρ commute q).trans (untwist (sites ρ q.out) (P.twistsAt ρ commute q.out)
      (fun i=>K (m i)) (fun _ _=>rfl) (fun i=>emb i.val.1 (m i)))
  let code := (Equiv.sigmaFiberEquiv (base P ρ)).symm.toEmbedding.trans
    ((Function.Embedding.refl (B ρ)).sigmaMap (β':=fun q : B ρ=>Untwisted ρ K q.out) F)
  refine ⟨code.trans (joinPaint ρ K),?_⟩
  intro x
  change (paint (code x).1.out (code x).2.out).wt (fun t=>t.1+1)=x.val.1
  rw [paint_wt,DecorationGraph.wt_out]
  exact (shape_weight π (data P x)).trans x.val.2.out.property

#print axioms actual_embedding
end KiwiLean.R418.AdmissibleSets

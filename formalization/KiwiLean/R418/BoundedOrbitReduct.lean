import KiwiLean.R418.IntrinsicTranspositionFibres
import KiwiLean.R418.PointPairWitness
import KiwiLean.R418.CanonicalAutomorphisms

/-! Any closed oligomorphic action has an *actual finite relational reduct* whose
full automorphism group contains the original group and has exactly its literal
transpositions. The arity cutoff is not assumed: each non-transposition has a
finite witness by closedness and there are only finitely many pair orbits. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u
variable {α:Type u}

def arityClosure (G:Subgroup (_root_.Equiv.Perm α)) (k:ℕ) : Subgroup (_root_.Equiv.Perm α) where
  carrier:={g | ∀S:Finset α,S.card≤k→∃h∈G,∀x∈S,h x=g x}
  one_mem':=fun _ _=>⟨1,G.one_mem,fun _ _=>rfl⟩
  mul_mem' {g h} hg hh S sk:=by
    obtain ⟨a,ha,ma⟩:=hg (S.map h.toEmbedding) (by rwa [card_map])
    obtain ⟨b,hb,mb⟩:=hh S sk
    exact ⟨a*b,G.mul_mem ha hb,fun x hx=>(congrArg a (mb x hx)).trans (ma _ (mem_map_of_mem h.toEmbedding hx))⟩
  inv_mem' {g} hg S sk:=by
    obtain ⟨a,ha,ma⟩:=hg (S.map g.symm.toEmbedding) (by rwa [card_map])
    refine ⟨a⁻¹,G.inv_mem ha,fun x hx=>?_⟩
    exact a.symm_apply_eq.mpr ((g.apply_symm_apply x).symm.trans (ma _ (mem_map_of_mem g.symm.toEmbedding hx)).symm)

theorem le_arityClosure (G:Subgroup (_root_.Equiv.Perm α)) (k:ℕ):G≤arityClosure G k :=
  fun _ h _ _=>⟨_,h,fun _ _=>rfl⟩

theorem arityClosure_closed (G:Subgroup (_root_.Equiv.Perm α)) (k:ℕ): finiteAgreementClosure (arityClosure G k)=arityClosure G k := by
  apply le_antisymm _ (le_finiteAgreementClosure _)
  intro p hp S sk
  obtain ⟨g,hg,gm⟩:=hp S; obtain ⟨f,hf,fm⟩:=hg S sk
  exact ⟨f,hf,fun x hx=>(fm x hx).trans (gm x hx)⟩

/-- Uniform finite arity detects *all* the original swaps simultaneously. -/
theorem exists_swap_detecting_arity [Infinite α] (G:Subgroup (_root_.Equiv.Perm α))
    (closed:finiteAgreementClosure G=G) (oligo:∀n,Finite (TupleOrbits G α n)) :
    ∃k:ℕ,∀x y:α, SwapPair (arityClosure G k) x y ↔ SwapPair G x y := by
  classical
  let W:=RepeatedPairOrbits G
  let : Fintype W:=@Fintype.ofFinite W (finite_assignment_orbits G (Fin 2) (oligo _))
  have one (x y:α) : ∃k:ℕ,_root_.Equiv.swap x y∈arityClosure G k → _root_.Equiv.swap x y∈G := by
    by_cases ok:_root_.Equiv.swap x y∈G
    · exact ⟨0,fun _=>ok⟩
    · have h:_root_.Equiv.swap x y∉finiteAgreementClosure G := by rwa [closed]
      change ¬∀S:Finset α,∃p∈G,∀z∈S,p z=_root_.Equiv.swap x y z at h
      push Not at h
      obtain ⟨S,hs⟩:=h
      refine ⟨S.card,fun good=>?_⟩
      obtain ⟨p,hp,m⟩:=good S le_rfl
      obtain ⟨z,hz,ne⟩:=hs p hp
      exact (ne (m z hz)).elim
  choose b ok using (fun o:W=>one (o.out 0) (o.out 1))
  let k:=univ.sup b
  let H:=arityClosure G k
  let incl:G≤H:=le_arityClosure G k
  refine ⟨k,fun x y=>?_⟩
  rw [swap_pair_iff,swap_pair_iff]
  refine ⟨fun h=>?_,fun h=>incl h⟩
  let v : Fin 2→α:=Fin.cases x (fun _=>y)
  let o:W:=Quotient.mk _ v
  obtain ⟨p,hp,_,move⟩:= (show MatchOrbit G ∅ o.out v from Quotient.exact (show Quotient.mk _ o.out=Quotient.mk _ v from o.out_eq))
  have xm:p (o.out 0)=x:=move 0
  have ym:p (o.out 1)=y:=move 1
  have img (J:Subgroup (_root_.Equiv.Perm α)) (hh:p∈J):
      _root_.Equiv.swap x y∈J ↔ _root_.Equiv.swap (o.out 0) (o.out 1)∈J := by
    have e:=IntrinsicTranspositions.swap_image_iff J ⟨p,hh⟩ (o.out 0) (o.out 1)
    change _root_.Equiv.swap (p (o.out 0)) (p (o.out 1))∈J ↔ _ at e
    simpa only [xm,ym] using e
  apply (img G hp).mpr
  apply ok o
  have ht:= (img H (incl hp)).mp h
  exact fun S sz=>ht S (sz.trans (le_sup (mem_univ o)))

def boundedLanguage (G:Subgroup (_root_.Equiv.Perm α)) (k:ℕ) : Language.{0,u} where
  Functions _:=Empty
  Relations n:={_o:(actionLanguage G).Relations n // n≤k}

instance boundedStructure (G:Subgroup (_root_.Equiv.Perm α)) (k:ℕ) : (boundedLanguage G k).Structure α where
  funMap f:=nomatch f
  RelMap r x:=orbitName G x=r.val

/-- Finitely many symbols *in total*, not merely finitely many at each arity. -/
theorem finite_bounded_symbols [Infinite α] (G:Subgroup (_root_.Equiv.Perm α)) (k:ℕ)
    (oligo:∀n,Finite (TupleOrbits G α n)) : Finite (boundedLanguage G k).Symbols := by
  let O (n:ℕ):=(actionLanguage G).Relations n
  let : ∀n,Finite (O n):=fun n=>finite_assignment_orbits G (Fin n) (oligo _)
  let V:=Σ i:Fin (k+1),O i.val
  let pack (v:V):Σ n,(boundedLanguage G k).Relations n:=⟨v.1.val,v.2,Nat.le_of_lt_succ v.1.isLt⟩
  let : Finite (Σ n,(boundedLanguage G k).Relations n):=Finite.of_surjective pack (by
    rintro ⟨n,o,h⟩; exact ⟨⟨⟨n,Nat.lt_succ_iff.mpr h⟩,o⟩,rfl⟩)
  change Finite ((Σ _:ℕ,Empty) ⊕ (Σ n,(boundedLanguage G k).Relations n))
  infer_instance

theorem arityClosure_iff_finite_automorphism (G:Subgroup (_root_.Equiv.Perm α)) (k:ℕ) (p:_root_.Equiv.Perm α):
    p∈arityClosure G k ↔ ∃e:α≃[boundedLanguage G k]α,e.toEquiv=p := by
  classical
  constructor
  · intro approx
    refine ⟨{ toEquiv := p
              map_fun' := by intro n f; exact nomatch f
              map_rel' := ?_ },rfl⟩
    intro n r x
    have sz:(univ.image x).card≤k:=(card_image_le.trans (by simpa only [card_univ,Fintype.card_fin] using r.property))
    obtain ⟨g,hg,gm⟩:=approx (univ.image x) sz
    change orbitName G (p∘x)=r.val ↔ orbitName G x=r.val
    have e:orbitName G x=orbitName G (p∘x):=Quotient.sound (show MatchOrbit G ∅ x (p∘x) from
      ⟨g,hg,by simp,fun i=>gm _ (mem_image_of_mem x (mem_univ i))⟩)
    rw [e]
  · rintro ⟨e,rfl⟩ S sk
    let f:Fin (Fintype.card S)≃S:=(Fintype.equivFin S).symm
    let v (i:Fin (Fintype.card S)) := (f i).val
    let r:(boundedLanguage G k).Relations (Fintype.card S):=⟨orbitName G v,by simpa only [Fintype.card_coe] using sk⟩
    have h:=e.map_rel' r v
    change orbitName G (e∘v)=orbitName G v ↔ _ at h
    obtain ⟨g,hg,_,gm⟩:=Quotient.exact (h.mpr rfl).symm
    refine ⟨g,hg,fun x hx=>?_⟩
    have eq:=gm (f.symm ⟨x,hx⟩)
    change g x=e x
    simpa only [v,f.apply_symm_apply,Function.comp_apply] using eq

#print axioms exists_swap_detecting_arity
#print axioms finite_bounded_symbols
#print axioms arityClosure_iff_finite_automorphism
end KiwiLean.R418.CanonicalLayers

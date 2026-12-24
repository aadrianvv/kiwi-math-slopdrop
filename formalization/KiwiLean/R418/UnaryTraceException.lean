import KiwiLean.R418.SetIndiscernible
import KiwiLean.R418.TupleCodingGrowth

/-! A genuinely pointwise strengthening on arbitrary infinite indiscernible sets:
one real parameter in any invariant binary incidence can cut off at most one
point on its smaller side. If it could select even two points against infinitely
many negatives, free relabelling of a finite subset produces a quadratic grid of
individual real cells read by a fixed binary incidence. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter
universe u
variable {α:Type u}

private theorem two_address_word {A T:Type*} [Fintype T] (B:Set A) (inf:Bᶜ.Infinite)
    {x y:A} (xb:x∈B) (yb:y∈B) (xy:x≠y) {u v:T} (uv:u≠v):
    ∃f:T↪A,∀t,f t∈B ↔ t=u ∨ t=v := by
  classical
  let : Infinite (Bᶜ:Set A):=inf.to_subtype
  let neg:T↪(Bᶜ:Set A):=(Fintype.equivFin T).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  let f (t:T):=if t=u then x else if t=v then y else (neg t).val
  have nX (t:T):x≠(neg t).val:=fun e=>(neg t).property (e ▸ xb)
  have nY (t:T):y≠(neg t).val:=fun e=>(neg t).property (e ▸ yb)
  have atu:f u=x:=ite_eq_left rfl
  have atv:f v=y:=by simp only [f,ite_eq_right uv.symm,ite_true]
  have atn (t:T) (a:t≠u) (b:t≠v):f t=(neg t).val:=by simp only [f,ite_eq_right a,ite_eq_right b]
  have iffU (t:T):f t=x ↔ t=u:=by
    constructor
    · intro h; by_contra a; by_cases b:t=v
      · exact xy (h.symm.trans (show f t=y from b.symm ▸ atv))
      · exact nX t (h.symm.trans (atn t a b))
    · rintro rfl; exact atu
  have iffV (t:T):f t=y ↔ t=v:=by
    constructor
    · intro h; by_contra b; by_cases a:t=u
      · exact xy ((show f t=x from a.symm ▸ atu).symm.trans h)
      · exact nY t (h.symm.trans (atn t a b))
    · rintro rfl; exact atv
  have inj:Function.Injective f:=by
    intro i j h
    by_cases iu:i=u
    · exact iu.trans ((iffU j).mp (h.symm.trans ((iffU i).mpr iu))).symm
    by_cases iv:i=v
    · exact iv.trans ((iffV j).mp (h.symm.trans ((iffV i).mpr iv))).symm
    have ju:j≠u:=fun e=>iu ((iffU i).mp (h.trans ((iffU j).mpr e)))
    have jv:j≠v:=fun e=>iv ((iffV i).mp (h.trans ((iffV j).mpr e)))
    exact neg.injective (Subtype.ext ((atn i iu iv).symm.trans (h.trans (atn j ju jv))))
  refine ⟨⟨f,inj⟩,fun i=>?_⟩
  change f i∈B ↔ _
  constructor
  · intro h; by_contra no
    have neU:i≠u:=fun e=>no (Or.inl e); have neV:i≠v:=fun e=>no (Or.inr e)
    exact (neg i).property ((atn i neU neV) ▸ h)
  · rintro (rfl|rfl); exact atu.symm ▸ xb; exact atv.symm ▸ yb

/-- Two positive addresses and arbitrarily many negative ones already force
normalized labelled liminf +infinity, with all original group parameters charged. -/
theorem two_point_trace_implies_top [Infinite α] (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A]
    (oligo:∀n,Finite (TupleOrbits G α n)) (D:Finset α) (ind:SetIndiscernible G A D)
    (R:α→α→Prop) (inv:∀g:G,(∀d∈D,g.val d=d)→∀s t,R (g.val s) (g.val t) ↔ R s t)
    (y:α) (pos:{a:A | R y a.val}.Nontrivial) (neg:{a:A | ¬R y a.val}.Infinite):
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  classical
  apply anchored_grids_liminf_top G D.card 2
  intro m n room
  let T:=Fin m⊕Fin m
  let t:T↪A:=(Fintype.equivFin T).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding A))
  obtain ⟨x,xb,w,wb,xy⟩:=pos
  have markers (z:Fin m×Fin m):∃c:α,∀s:T,R c (t s).val ↔ s=Sum.inl z.1 ∨ s=Sum.inr z.2:=by
    obtain ⟨f,eval⟩:=two_address_word {a:A | R y a.val} neg xb wb xy (u:=(Sum.inl z.1:T)) (v:=Sum.inr z.2) (by intro h; cases h)
    obtain ⟨g,hg,fix,move⟩:=set_indisc_index ind f t
    refine ⟨g y,fun s=>?_⟩
    have eq:g (f s).val=(t s).val:=move s
    rw [←eq]; exact (inv ⟨g,hg⟩ fix y (f s).val).trans (eval s)
  choose c cell using markers
  let P:=D∪(univ.image (fun s:T=>(t s).val))
  let C:=univ.image c
  have address {z w:Fin m×Fin m} (h:∀s:T,R (c z) (t s).val↔R (c w) (t s).val):z=w:=by
    have l:= (cell w (.inl z.1)).mp ((h _).mp ((cell z (.inl z.1)).mpr (Or.inl rfl)))
    have r:= (cell w (.inr z.2)).mp ((h _).mp ((cell z (.inr z.2)).mpr (Or.inr rfl)))
    exact Prod.ext (Sum.inl.inj (l.resolve_right (by simp))) (Sum.inr.inj (r.resolve_left (by simp)))
  have cc:C.card=m^2:=by
    have inj:Function.Injective c:=fun _ _ h=>address (fun _=>h ▸ Iff.rfl)
    simp only [C,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  have budget:P.card≤D.card+m*2:=calc
    P.card≤D.card+(univ.image (fun s:T=>(t s).val)).card:=card_union_le _ _
    _ ≤D.card+m*2:=Nat.add_le_add_left (card_image_le.trans (by simp [T,mul_two])) _
  refine ⟨P.card,budget,?_⟩
  rw [←cc]
  let : Finite (TupleOrbits G α n):=oligo n
  apply anchored_cell_orbit_count G P C (budget.trans room)
  intro g fixed a ha b hb ab
  obtain ⟨z,_,rfl⟩:=mem_image.mp ha; obtain ⟨w,_,rfl⟩:=mem_image.mp hb
  apply congrArg c; apply address
  intro s
  have mv:=inv g (fun d hd=>fixed d (mem_union_left _ hd)) (c z) (t s).val
  rw [ab,fixed _ (mem_union_right _ (mem_image_of_mem _ (mem_univ s)))] at mv
  exact mv.symm

/-- Every actual invariant unary cut of an infinite indiscernible set by one
additional real has side size at most one. This includes arbitrary finite prior
parameters and does not assume stability or a decomposition. -/
theorem finite_rate_unary_trace_single_exception [Infinite α] (G:Subgroup (Equiv.Perm α)) (A:Set α)
    [Infinite A] (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (D:Finset α) (ind:SetIndiscernible G A D) (R:α→α→Prop)
    (inv:∀g:G,(∀d∈D,g.val d=d)→∀s t,R (g.val s) (g.val t) ↔ R s t) (y:α):
    {a:A | R y a.val}.Subsingleton ∨ {a:A | ¬R y a.val}.Subsingleton := by
  classical
  by_contra no
  have plus:=Set.not_subsingleton_iff.mp (fun h=>no (Or.inl h))
  have minus:=Set.not_subsingleton_iff.mp (fun h=>no (Or.inr h))
  by_cases inf:{a:A | ¬R y a.val}.Infinite
  · exact low (two_point_trace_implies_top G A oligo D ind R inv y plus inf)
  · have negF:Set.Finite {a:A | ¬R y a.val}:=Classical.not_not.mp inf
    have bigger := negF.infinite_compl
    exact low (two_point_trace_implies_top G A oligo D ind (fun a b=>¬R a b)
      (fun g fg s t=>(inv g fg s t).not) y minus bigger)

#print axioms two_point_trace_implies_top
#print axioms finite_rate_unary_trace_single_exception
end KiwiLean.R418.CanonicalLayers

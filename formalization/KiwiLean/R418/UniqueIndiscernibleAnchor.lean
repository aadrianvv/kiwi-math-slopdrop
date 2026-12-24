import KiwiLean.R418.IndiscerniblePairCoding
import KiwiLean.R418.NamedIndiscernibleSet

/-! A real that breaks an infinite indiscernible set cannot have *two* possible
single-point repairs. Otherwise one bad tuple must contain both exceptional sites.
Name its other finitely many entries. Its actual orbit then selects one unordered
pair from an infinite freely permutable set, contradicting the true grid obstruction. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter StronglyMinimalAction
universe u
variable {α:Type u}

def DeleteRestores (G:Subgroup (Equiv.Perm α)) (A:Set α) (D:Finset α) (a:A):Prop:=
  ∀n,∀p q:Fin n↪A,(∀i,p i≠a)→(∀j,q j≠a)→MatchOrbit G D (Subtype.val∘p) (Subtype.val∘q)

private theorem witness_through_both (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A] (D:Finset α)
    {a b:A} (ha:DeleteRestores G A D a) (hb:DeleteRestores G A D b) (bad:¬SetIndiscernible G A D):
    ∃n,∃t:Fin n↪A,∀s:Fin n↪A,MatchOrbit G D (Subtype.val∘t) (Subtype.val∘s) →
      (∃i,s i=a) ∧ (∃j,s j=b) := by
  classical
  unfold SetIndiscernible at bad; push Not at bad
  obtain ⟨n,p,q,pq⟩:=bad
  let ban:Finset A:={a,b}
  let U:=((ban:Set A)ᶜ:Set A)
  let : Infinite U:=ban.finite_toSet.infinite_compl.to_subtype
  let r0:Fin n↪U:=Fin.valEmbedding.trans (Infinite.natEmbedding U)
  let r:=r0.trans (Function.Embedding.subtype _)
  have ra (i:Fin n):r i≠a:=fun h=>(r0 i).property (show r i∈ban by rw [h]; exact mem_insert_self _ _)
  have rb (i:Fin n):r i≠b:=fun h=>(r0 i).property (show r i∈ban by rw [h]; exact mem_insert_of_mem (mem_singleton_self _))
  have miss:∃t:Fin n↪A,¬MatchOrbit G D (Subtype.val∘t) (Subtype.val∘r):=by
    by_cases h:MatchOrbit G D (Subtype.val∘p) (Subtype.val∘r)
    · exact ⟨q,fun k=>pq (h.trans k.symm)⟩
    · exact ⟨p,h⟩
  obtain ⟨t,tbad⟩:=miss
  refine ⟨n,t,fun s good=>⟨?_,?_⟩⟩
  · by_contra! no; exact tbad (good.trans (ha n s r no ra))
  · by_contra! no; exact tbad (good.trans (hb n s r no rb))

/-- Each real in contact with an infinite indiscernible set has at most one
deletable site. No stability is needed for uniqueness (stability supplies existence). -/
theorem finite_rate_unique_indiscernible_anchor [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (A:Set α) [Infinite A] (D:Finset α) (ind:SetIndiscernible G A D)
    (y:α) (bad:¬SetIndiscernible G A (insert y D)):
    {a:A | DeleteRestores G A (insert y D) a}.Subsingleton := by
  classical
  intro a ha b hb
  by_contra ab
  obtain ⟨n,t,hit⟩:=witness_through_both G A (insert y D) ha hb bad
  obtain ⟨⟨i,ti⟩,⟨j,tj⟩⟩:=hit t (MatchOrbit.refl ..)
  let pads:= (univ.filter (fun k:Fin n=>k≠i ∧ k≠j)).image (fun k=>(t k).val)
  let W:=A\(pads:Set α)
  let E:=D∪pads
  have within (x:α) (hx:x∈pads):x∈A:=by obtain ⟨k,_,rfl⟩:=mem_image.mp hx; exact (t k).property
  have other (k:Fin n) (ki:k≠i) (kj:k≠j):(t k).val∈pads:=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ki,kj⟩)
  have out {k:Fin n} (tag:k=i ∨ k=j):(t k).val∉pads:=by
    intro inside; obtain ⟨v,hv,eq⟩:=mem_image.mp inside
    have e:v=k:=t.injective (Subtype.ext eq)
    exact tag.elim (fun h=>(mem_filter.mp hv).2.1 (e.trans h)) (fun h=>(mem_filter.mp hv).2.2 (e.trans h))
  have ao:a.val∉pads:=ti ▸ out (Or.inl rfl)
  have bo:b.val∉pads:=tj ▸ out (Or.inr rfl)
  let aw:W:=⟨a.val,a.property,ao⟩; let bw:W:=⟨b.val,b.property,bo⟩
  let : Infinite W:=(show A.Infinite from Set.infinite_coe_iff.mp inferInstance).sdiff pads.finite_toSet |>.to_subtype
  have indW:SetIndiscernible G W E:=set_indisc_outside_internal_names G A D pads ind within
  let R (z x v:α):=∃g:G,Fixes G E g ∧ g.val y=z ∧ g.val a.val=x ∧ g.val b.val=v
  have inv (g:G) (fg:Fixes G E g) (z x v:α):R (g.val z) (g.val x) (g.val v)↔R z x v:=by
    constructor
    · rintro ⟨h,fh,hz,hx,hv⟩
      exact ⟨g⁻¹*h,fixes_mul G (fixes_inv G fg) fh,g.val.symm_apply_eq.mpr hz,g.val.symm_apply_eq.mpr hx,g.val.symm_apply_eq.mpr hv⟩
    · rintro ⟨h,fh,hz,hx,hv⟩
      exact ⟨g*h,fixes_mul G fg fh,congrArg g.val hz,congrArg g.val hx,congrArg g.val hv⟩
  apply low
  apply exclusive_pair_trace_implies_top G W oligo E indW R inv y aw bw
    (fun h=>ab (Subtype.ext (congrArg (fun t:W=>t.val) h))) ⟨1,fixes_one G _,rfl,rfl,rfl⟩
  intro x z xz h
  obtain ⟨g,fg,gy,gx,gz⟩:=h
  have fixed (k:Fin n) (ki:k≠i) (kj:k≠j):g.val (t k).val=(t k).val:=fg _ (mem_union_right _ (other k ki kj))
  have inside (k:Fin n):g.val (t k).val∈A:=by
    by_cases ki:k=i
    · subst k; rw [ti,gx]; exact x.property.1
    by_cases kj:k=j
    · subst k; rw [tj,gz]; exact z.property.1
    rw [fixed k ki kj]; exact (t k).property
  let s:Fin n↪A:=⟨fun k=>⟨g.val (t k).val,inside k⟩,fun k l e=>t.injective (Subtype.ext (g.val.injective (congrArg Subtype.val e)))⟩
  have moved:MatchOrbit G (insert y D) (Subtype.val∘t) (Subtype.val∘s):=⟨g.val,g.property,
    fun v hv=>(mem_insert.mp hv).elim (fun e=>e ▸ gy) (fun hd=>fg _ (mem_union_left _ hd)),fun _=>rfl⟩
  obtain ⟨⟨k,sk⟩,⟨l,sl⟩⟩:=hit s moved
  have endpoint (c:A) (free:c.val∉pads) {k:Fin n} (sc:s k=c):x.val=c.val ∨ z.val=c.val := by
    have val:g.val (t k).val=c.val:=congrArg Subtype.val sc
    by_cases ki:k=i
    · subst k; rw [ti,gx] at val; exact Or.inl val
    by_cases kj:k=j
    · subst k; rw [tj,gz] at val; exact Or.inr val
    exact (free (val ▸ (fixed k ki kj).symm ▸ other k ki kj)).elim
  obtain xa|za:=endpoint a ao sk <;> obtain xb|zb:=endpoint b bo sl
  · exact (ab (Subtype.ext (xa.symm.trans xb))).elim
  · exact Or.inl ⟨Subtype.ext xa,Subtype.ext zb⟩
  · exact Or.inr ⟨Subtype.ext xb,Subtype.ext za⟩
  · exact (ab (Subtype.ext (za.symm.trans zb))).elim

#print axioms finite_rate_unique_indiscernible_anchor
end KiwiLean.R418.CanonicalLayers

import KiwiLean.R418.WeightedGraphInflation
import KiwiLean.R418.SupportedBlockActions

/-! True group acting inside an arbitrary block while fixing every outside point.
Its orbit series bounds exactly the admissible exterior palettes of inflated coloured
relations, degree by degree, without choosing between the points of a block. -/
namespace KiwiLean.R418.WeightedGraphInflation
open Finset MulAction OccupiedSetPattern
variable {α β T : Type*}

private theorem slice_weight (C : Set α) (w : T→ℕ) (a : DecorationGraph α T)
    (inside : ∀p∈a.graph,p.1∈C) : (a.slice (incl C)).wt w=a.wt w := by
  classical
  rw [DecorationGraph.wt_slice_filter]
  have all : a.graph.filter (fun p=>p.1∈Set.range (incl C))=a.graph := by
    apply filter_eq_self.mpr
    intro p hp; exact ⟨⟨p.1,inside p hp⟩,rfl⟩
  rw [all]; rfl

private theorem slice_lift (C : Set α) (a b : DecorationGraph α T)
    (ha : ∀p∈a.graph,p.1∈C) (hb : ∀p∈b.graph,p.1∈C) (f : Equiv.Perm C)
    (moved : (a.slice (incl C)).change f=b.slice (incl C)) : a.change (f.viaEmbedding (incl C))=b := by
  apply (DecorationGraph.change_ext _ _ _).mpr
  intro x t
  by_cases hx : x∈C
  · let y : C := ⟨x,hx⟩
    have base := (DecorationGraph.change_ext _ _ _).mp moved y t
    rw [DecorationGraph.mem_slice,DecorationGraph.mem_slice] at base
    have e : f.viaEmbedding (incl C) x=(f y).val := f.viaEmbedding_apply (incl C) y
    rw [e]; exact base
  · have off : x∉Set.range (incl C) := fun ⟨y,e⟩=>hx (e ▸ y.property)
    rw [f.viaEmbedding_apply_of_notMem (incl C) x off]
    exact ⟨fun h=>False.elim (hx (ha _ h)),fun h=>False.elim (hx (hb _ h))⟩

/-- All true admissible exterior types inside the block inject into the genuine
supported local orbit level of the *same* weight. -/
theorem local_palette_embedding (G : Subgroup (Equiv.Perm α)) (π : α→β) (w : T→ℕ) (pos : ∀t,0<w t)
    (c : β) (m : ℕ) :
    Nonempty ((family G w π).Palette (cells (fun p : Space α w=>π p.1) c) m ↪
      {o : DecorationGraph.Orbits (supportedGroup G (cells π c)) T // DecorationGraph.orbitWt _ w o=m}) := by
  classical
  let C := cells π c
  let U := cells (fun p : Space α w=>π p.1) c
  let A := (family G w π).Palette U m
  let H := supportedGroup G C
  have witness (q:A) : ∃(s : LocalSets U m) (a : DecorationGraph α T),Quotient.mk _ s=q.val ∧ inflate w a=s.val.val := by
    obtain ⟨s,e,a,ok⟩ := q.property; exact ⟨s,a,e,ok⟩
  choose s a eq real using witness
  have inside (q:A) (p) (hp:p∈(a q).graph) : p.1∈C := by
    obtain ⟨x,t⟩ := p
    have mem := (mem_inflate w (a q) x t ⟨0,pos t⟩).mpr hp
    rw [real q] at mem
    exact (s q).property _ mem
  let code (q:A) : {o : DecorationGraph.Orbits H T //DecorationGraph.orbitWt H w o=m} :=
    ⟨Quotient.mk _ ((a q).slice (incl C)),(slice_weight C w _ (inside q)).trans ((card_inflate w (a q)).symm.trans
      ((congrArg Finset.card (real q)).trans (s q).val.property))⟩
  refine ⟨⟨code,?_⟩⟩
  intro x y he
  obtain ⟨f,hf⟩ := Quotient.exact (congrArg Subtype.val he)
  let h := f.val.viaEmbedding (incl C)
  have hh : h∈G := f.property
  have transported : (a y).change h=a x := slice_lift C _ _ (inside y) (inside x) f.val hf
  apply Subtype.ext
  rw [←eq x,←eq y]
  apply Quotient.sound
  apply exterior_set_eq_map.mpr
  intro D hD
  let g : Group G w := ⟨lifted w h,⟨h,hh,rfl⟩⟩
  refine ⟨g⁻¹,?_,?_⟩
  · intro p hp
    have off : p.1∉Set.range (incl C) := by
      rintro ⟨v,e⟩; apply hD p hp
      change p.1∈C
      rw [←e]; exact v.property
    have fix : g.val p=p := Prod.ext (f.val.viaEmbedding_apply_of_notMem _ _ off) rfl
    exact (g.val.symm_apply_eq).mpr fix.symm
  · have mv : (s y).val.val.map g.val.toEmbedding=(s x).val.val := by
      rw [←real x,←real y]; exact (equivariant w h (a y)).trans (congrArg (inflate w) transported)
    rw [←mv,Finset.map_map]
    have back : g.val.toEmbedding.trans g.val.symm.toEmbedding=Function.Embedding.refl _ :=
      Function.Embedding.ext (fun u=>g.val.symm_apply_apply u)
    change (s y).val.val.map (g.val.toEmbedding.trans g.val.symm.toEmbedding)=(s y).val.val
    rw [back,Finset.map_refl]

#print axioms local_palette_embedding
end KiwiLean.R418.WeightedGraphInflation

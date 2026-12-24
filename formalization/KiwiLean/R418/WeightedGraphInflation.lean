import KiwiLean.R418.AdmissibleSetPalettes

/-! A colour of weight w contributes an indivisible packet of precisely w physical
sites. Equivariant inflation implements the weight as ordinary cardinality without
allowing fragments of unused high-weight colours into the size-one palette. -/
namespace KiwiLean.R418.WeightedGraphInflation
open Finset MulAction
variable {α β T : Type*}

abbrev Slot (w : T→ℕ) := Option ((t : T)×Fin (w t))
abbrev Space (α : Type*) (w : T→ℕ) := α×Slot w

private def child (w : T→ℕ) (p : α×T) : Fin (w p.2) ↪ Space α w :=
  ⟨fun i=>(p.1,some ⟨p.2,i⟩),fun _ _ h=>sigma_mk_injective (β:=fun t:T=>Fin (w t)) (i:=p.2) (Option.some.inj (congrArg Prod.snd h))⟩

noncomputable def inflate (w : T→ℕ) (a : DecorationGraph α T) : Finset (Space α w) := by
  classical exact a.graph.biUnion (fun p=>univ.map (child w p))

@[simp] theorem mem_inflate (w : T→ℕ) (a : DecorationGraph α T) (x : α) (t : T) (i : Fin (w t)) :
    (x, some ⟨t,i⟩)∈inflate w a ↔ (x,t)∈a.graph := by
  classical
  constructor
  · intro h
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp h
    obtain ⟨j,_,e⟩ := mem_map.mp hz
    have ex : p.1=x := congrArg Prod.fst e
    have et : p.2=t := congrArg Sigma.fst (Option.some.inj (congrArg Prod.snd e))
    have eqp : p=(x,t) := Prod.ext ex et
    exact eqp ▸ hp
  · intro h
    exact mem_biUnion.mpr ⟨(x,t),h,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩

@[simp] theorem no_dummy (w : T→ℕ) (a : DecorationGraph α T) (x : α) : (x,none)∉inflate w a := by
  classical
  intro h; obtain ⟨p,_,hz⟩ := mem_biUnion.mp h; obtain ⟨j,_,e⟩ := mem_map.mp hz
  exact Option.some_ne_none _ (congrArg Prod.snd e)

theorem card_inflate (w : T→ℕ) (a : DecorationGraph α T) : (inflate w a).card=a.wt w := by
  classical
  unfold inflate DecorationGraph.wt
  rw [card_biUnion]
  · simp
  · intro p _ q _ ne
    apply disjoint_left.mpr
    intro x h h'
    obtain ⟨i,_,e⟩ := mem_map.mp h; obtain ⟨j,_,f⟩ := mem_map.mp h'
    have he := e.trans f.symm
    have ex : p.1=q.1 := congrArg (Prod.fst : Space α w→α) he
    have et : p.2=q.2 := congrArg Sigma.fst (Option.some.inj (congrArg (Prod.snd : Space α w→Slot w) he))
    exact ne (Prod.ext ex et)

theorem injective (w : T→ℕ) (positive : ∀t,0<w t) : Function.Injective (inflate (α:=α) w) := by
  intro a b he
  apply DecorationGraph.ext
  ext ⟨x,t⟩
  exact (mem_inflate w a x t ⟨0,positive t⟩).symm.trans (he ▸ mem_inflate w b x t ⟨0,positive t⟩)

def lifted (w : T→ℕ) : Equiv.Perm α →*Equiv.Perm (Space α w) where
  toFun g := g.prodCongr (Equiv.refl (Slot w))
  map_one' := Equiv.ext (fun _=>rfl)
  map_mul' _ _ := Equiv.ext (fun _=>rfl)

theorem lift_inj (w : T→ℕ) : Function.Injective (lifted (α:=α) w) := by
  intro f g he
  exact Equiv.ext (fun x=>congrArg (fun e : Equiv.Perm (Space α w)=>(e (x,none)).1) he)

abbrev Group (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) := G.map (lifted w)

noncomputable def liftEquiv (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) : G≃*Group G w :=
  MulEquiv.ofBijective ((lifted w).subgroupMap G) ⟨fun x y h=>Subtype.ext (lift_inj w (congrArg Subtype.val h)),
    fun g=>by obtain ⟨h,hh,eq⟩ := g.property; exact ⟨⟨h,hh⟩,Subtype.ext eq⟩⟩

theorem equivariant (w : T→ℕ) (g : Equiv.Perm α) (a : DecorationGraph α T) :
    (inflate w a).map ((lifted w g).toEmbedding)=inflate w (a.change g) := by
  ext ⟨x,j⟩
  obtain ⟨y,rfl⟩ := g.surjective x
  have mapped := Finset.mem_map' ((lifted w g).toEmbedding) (a:=(y,j)) (s:=inflate w a)
  change ((lifted w g).toEmbedding (y,j))∈_ ↔ _
  rw [mapped]
  cases j with
  | none => exact ⟨fun h=>(no_dummy w a y h).elim,fun h=>(no_dummy w (a.change g) (g y) h).elim⟩
  | some z => rcases z with ⟨t,i⟩; exact (mem_inflate _ _ _ _ _).trans ((DecorationGraph.mem_change g a y t).symm.trans (mem_inflate w (a.change g) (g y) t i).symm)

noncomputable def part (π : α→β) (a : DecorationGraph α T) (c : β) : DecorationGraph α T := by
  classical exact ⟨a.graph.filter (fun p=>π p.1=c)⟩

theorem localize (w : T→ℕ) (π : α→β) (a : DecorationGraph α T) (c:β) :
    OccupiedSetPattern.piece (fun p : Space α w=>π p.1) (inflate w a) c=inflate w (part π a c) := by
  classical
  ext ⟨x,j⟩
  rw [OccupiedSetPattern.mem_piece]
  cases j with
  | none => simp
  | some z => rcases z with ⟨t,i⟩; simp [part]

/-- The admissibility condition is literal equality to an inflation, not an external
growth requirement. It is invariant and survives taking any partition slice. -/
def family (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) (π : α→β) :
    AdmissibleSets (Group G w) (fun p : Space α w=>π p.1) where
  ok s := ∃a : DecorationGraph α T,inflate w a=s
  translate g s hs := by
    obtain ⟨a,rfl⟩ := hs
    obtain ⟨h,_,eq⟩ := g.property
    exact ⟨a.change h,eq ▸ (equivariant w h a).symm⟩
  localize s hs c := by obtain ⟨a,rfl⟩ := hs; exact ⟨part π a c,(localize w π a c).symm⟩

#print axioms card_inflate
#print axioms family
end KiwiLean.R418.WeightedGraphInflation

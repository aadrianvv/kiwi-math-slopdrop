import KiwiLean.R418.CellularActions
import KiwiLean.R418.WreathSeries
import Mathlib.Data.Finset.Preimage
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Ordinary coloured finite relations. A genuine ordinary decoration is
the graph of a partial function; we allow all finite binary relations
as an upper bound. This enlarges each orbit series but **does not**
identify distinct true decorations, as all transports act only on the
first coordinate. Positive weights make this relaxed class summable
under exactly the same finite/product/wreath induction. -/
namespace KiwiLean.R418
open Finset MulAction
variable {α β κ T : Type*}

@[ext] structure DecorationGraph (α T : Type*) where
  graph : Finset (α × T)

namespace DecorationGraph
def change (e : α ≃ β) (a : DecorationGraph α T) : DecorationGraph β T :=
  ⟨a.graph.map (e.prodCongr (Equiv.refl T)).toEmbedding⟩

@[simp] theorem mem_change (e : α ≃ β) (a : DecorationGraph α T) (x : α) (t : T) :
    (e x,t)∈(a.change e).graph ↔ (x,t)∈a.graph :=
  mem_map' (e.prodCongr (Equiv.refl T)).toEmbedding (a:=(x,t)) (s:=a.graph)

theorem change_ext (e : α ≃ β) (a : DecorationGraph α T) (b : DecorationGraph β T) :
    a.change e=b ↔ ∀x t,(x,t)∈a.graph ↔ (e x,t)∈b.graph := by
  constructor
  · rintro rfl x t; exact (mem_change _ _ _ _).symm
  · intro h
    apply DecorationGraph.ext
    ext p
    obtain ⟨y,t⟩ := p
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (mem_change _ _ _ _).trans (h x t)

instance (H : Subgroup (Equiv.Perm α)) : MulAction H (DecorationGraph α T) where
  smul g a := a.change g.val
  one_smul a := (change_ext _ a a).mpr (fun _ _=>Iff.rfl)
  mul_smul g h a := (change_ext _ _ _).mpr (fun x t => ((mem_change g.val (a.change h.val) (h.val x) t).trans (mem_change h.val a x t)).symm)

def wt (w : T→ℕ) (a : DecorationGraph α T) := ∑p∈a.graph,w p.2
@[simp] theorem wt_change (w : T→ℕ) (e : α ≃ β) (a : DecorationGraph α T) :
    (a.change e).wt w=a.wt w := by simp [wt,change]

abbrev Orbits (H : Subgroup (Equiv.Perm α)) (T : Type*) :=
  orbitRel.Quotient H (DecorationGraph α T)

def orbitWt (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) : Orbits H T→ℕ :=
  Quotient.lift (wt w) (by intro a b he; obtain ⟨g,hg⟩ := he; rw [←hg]; exact wt_change w g.val b)

theorem eq_of_out_smul {H : Subgroup (Equiv.Perm α)} {a b : Orbits H T}
    (g : H) (h : g • b.out=a.out) : a=b := by
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := Quotient.sound ⟨g,h⟩
       _ = b := b.out_eq

def Series (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) (z : ℝ) :=
  Summable (fun o : Orbits H T => z^(orbitWt H w o))

theorem wt_out (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) (o : Orbits H T) :
    o.out.wt w=orbitWt H w o := congrArg (orbitWt H w) o.out_eq

theorem finite_series [Finite α] (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) {z : ℝ}
    (hz : 0≤z) (base : Summable (fun t=>z^(w t))) : Series H w z := by
  classical
  have one : Summable (fun _ : α=>(1:ℝ)) := Summable.of_finite
  have allsub : Summable (fun p : α×T=>z^(w p.2)) := by
    simpa only [one_mul] using one.mul_of_nonneg base (fun _=>zero_le_one) (fun _=>pow_nonneg hz _)
  let code (o : Orbits H T) := o.out.graph
  have inj : Function.Injective code := fun a b eq => a.out_eq.symm.trans
    ((congrArg (Quotient.mk _) (DecorationGraph.ext eq)).trans b.out_eq)
  exact ((summable_finsetProd_of_summable_nonneg (fun _=>pow_nonneg hz _) allsub).comp_injective inj).congr
    (fun o=>by
      change (∏p∈o.out.graph,z^(w p.2))=_
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (z^·) (wt_out H w o))

/-- Taking a larger group only makes orbits coarser; the natural
choice of one old orbit in each new orbit preserves the exact weight. -/
theorem super_series {H K : Subgroup (Equiv.Perm α)} (le : H≤K) (w : T→ℕ) (z : ℝ)
    (small : Series H w z) : Series K w z := by
  let code (a : Orbits K T) : Orbits H T := Quotient.mk _ a.out
  have inj : Function.Injective code := by
    intro a b he
    obtain ⟨g,hg⟩ := Quotient.exact he
    exact eq_of_out_smul (⟨g.val,le g.property⟩:K) hg
  exact (small.comp_injective inj).congr (fun o=>congrArg (z^·) (wt_out _ w o))

theorem conjugate_series (H : Subgroup (Equiv.Perm α)) (e : α≃β) (w : T→ℕ) (z : ℝ)
    (small : Series H w z) : Series (H.map e.permCongrHom.toMonoidHom) w z := by
  let K := H.map e.permCongrHom.toMonoidHom
  let code (a : Orbits K T) : Orbits H T := Quotient.mk _ (a.out.change e.symm)
  have inj : Function.Injective code := by
    intro a b he
    obtain ⟨h,hh⟩ := Quotient.exact he
    let g : K := ⟨e.permCongr h.val,⟨h.val,h.property,rfl⟩⟩
    change (b.out.change e.symm).change h.val=a.out.change e.symm at hh
    have move := (change_ext h.val _ _).mp hh
    have H' : g • b.out=a.out := by
      apply (change_ext g.val _ _).mpr
      intro y t
      obtain ⟨x,rfl⟩ := e.surjective y
      calc (e x,t)∈b.out.graph ↔ (x,t)∈(b.out.change e.symm).graph := by simpa using (mem_change e.symm b.out (e x) t).symm
           _ ↔ (h.val x,t)∈(a.out.change e.symm).graph := move x t
           _ ↔ (e (h.val x),t)∈a.out.graph := by simpa using mem_change e.symm a.out (e (h.val x)) t
           _ ↔ _ := by simp [g,Equiv.permCongr_apply]
    exact eq_of_out_smul g H'
  exact (small.comp_injective inj).congr (fun o=>congrArg (z^·) ((wt_change w e.symm o.out).trans (wt_out _ w o)))

noncomputable def slice (e : α ↪ β) (a : DecorationGraph β T) : DecorationGraph α T :=
  ⟨a.graph.preimage ((e.prodMap (Function.Embedding.refl T)) : α×T→β×T)
    (e.prodMap (Function.Embedding.refl T)).injective.injOn⟩

@[simp] theorem mem_slice (e : α ↪ β) (a : DecorationGraph β T) (x : α) (t : T) :
    (x,t)∈(a.slice e).graph ↔ (e x,t)∈a.graph := Finset.mem_preimage (hf:=(e.prodMap (Function.Embedding.refl T)).injective.injOn)

open Classical in
theorem wt_slice_filter (e : α ↪ β) (a : DecorationGraph β T) (w : T→ℕ) :
    (a.slice e).wt w = ∑p∈a.graph with p.1∈Set.range e,w p.2 := by
  classical
  let f := e.prodMap (Function.Embedding.refl T)
  have eq : (a.slice e).graph.map f=a.graph.filter (fun p=>p.1∈Set.range e) := by
    ext p
    obtain ⟨y,t⟩ := p
    constructor
    · rintro h
      obtain ⟨⟨x,j⟩,hx,he⟩ := mem_map.mp h
      change (e x,j)=(y,t) at he
      cases he
      exact mem_filter.mpr ⟨(mem_slice _ _ _ _).mp hx,⟨x,rfl⟩⟩
    · intro h
      obtain ⟨ht,⟨x,rfl⟩⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨(x,t),(mem_slice _ _ _ _).mpr ht,rfl⟩
  rw [←eq,sum_map]
  rfl

theorem sum_series (H : Subgroup (Equiv.Perm α)) (K : Subgroup (Equiv.Perm β))
    (w : T→ℕ) {z : ℝ} (hz : 0≤z) (ha : Series H w z) (hb : Series K w z) :
    Series (cellularSum H K) w z := by
  classical
  let J := cellularSum H K
  let left (a : DecorationGraph (α⊕β) T) := a.slice (Function.Embedding.inl : α ↪ α⊕β)
  let right (a : DecorationGraph (α⊕β) T) := a.slice (Function.Embedding.inr : β ↪ α⊕β)
  let code (o : Orbits J T) : Orbits H T × Orbits K T := (Quotient.mk _ (left o.out),Quotient.mk _ (right o.out))
  have split (a : DecorationGraph (α⊕β) T) : (left a).wt w+(right a).wt w=a.wt w := by
    rw [show (left a).wt w=_ from wt_slice_filter _ a w,show (right a).wt w=_ from wt_slice_filter _ a w]
    have comp (p : (α⊕β)×T) :
        (p.1∈Set.range (Function.Embedding.inr : β↪α⊕β)) ↔ p.1∉Set.range (Function.Embedding.inl : α↪α⊕β) := by
      rcases p with ⟨a|b,t⟩ <;> simp
    simpa only [wt,comp] using (sum_filter_add_sum_filter_not a.graph
      (fun p=>p.1∈Set.range (Function.Embedding.inl : α↪α⊕β)) (fun p=>w p.2))
  have inj : Function.Injective code := by
    intro a b eq
    obtain ⟨h,hh⟩ := Quotient.exact (congrArg Prod.fst eq)
    obtain ⟨k,hk⟩ := Quotient.exact (congrArg Prod.snd eq)
    let g : J := ⟨Equiv.sumCongr h.val k.val,⟨(h.val,k.val),⟨h.property,k.property⟩,rfl⟩⟩
    have move : g • b.out=a.out := by
      apply (change_ext g.val _ _).mpr
      rintro (x|y) t
      · exact (mem_slice _ _ _ _).symm.trans (((change_ext h.val _ _).mp hh x t).trans (mem_slice _ _ _ _))
      · exact (mem_slice _ _ _ _).symm.trans (((change_ext k.val _ _).mp hk y t).trans (mem_slice _ _ _ _))
    exact eq_of_out_smul g move
  exact ((ha.mul_of_nonneg hb (fun _=>pow_nonneg hz _) (fun _=>pow_nonneg hz _)).comp_injective inj).congr
    (fun o=>by change z^((left o.out).wt w)*z^((right o.out).wt w)=_; rw [←pow_add,split,wt_out])

end DecorationGraph
#print axioms DecorationGraph.finite_series
#print axioms DecorationGraph.sum_series
end KiwiLean.R418

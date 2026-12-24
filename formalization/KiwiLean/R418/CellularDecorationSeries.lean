import KiwiLean.R418.DecorationGraphs
import KiwiLean.R418.WreathOrbitTypes
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Ordinary decoration series throughout the actual generated cellular
class. The copy step recovers independently acting copies and one real
permutation of the copy indices, not just a numerical Euler product. -/
namespace KiwiLean.R418
open Finset MulAction
variable {α β κ X T G : Type*} [Group G] [MulAction G X]

theorem wreathInventory_prod (a : OccupiedCopies κ X)
    (b : orbitRel.Quotient G X→ℝ) :
    (wreathOrbitInventory G a).prod (fun t k=>b t^k)=∏i : a.support,b (copyOrbitLabel G a i) := by
  classical
  let L := copyOrbitLabel G a
  let S := univ.image L
  have within : (wreathOrbitInventory G a).support⊆S := Finsupp.support_onFinset_subset
  rw [Finsupp.prod_of_support_subset _ within _ (fun _ _=>pow_zero _)]
  have row (t : orbitRel.Quotient G X) :
      b t ^ (wreathOrbitInventory G a t) = ∏i∈univ.filter (fun i=>L i=t),b (L i) := by
    have card : (wreathOrbitInventory G a t)=(univ.filter (fun i=>L i=t)).card := by
      change Nat.card {i : a.support // L i=t}=_
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun i=>by simp)
    rw [card,←prod_const]
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp_rw [row]
  exact prod_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=L) (fun i hi=>mem_image_of_mem L hi) fun i=>b (L i)

namespace DecorationGraph
abbrev Positive (α T : Type*) := {a : DecorationGraph α T // a.graph.Nonempty}

instance positiveAction (H : Subgroup (Equiv.Perm α)) : MulAction H (Positive α T) where
  smul g a := ⟨g • a.val,by obtain ⟨⟨x,t⟩,hx⟩ := a.property; exact ⟨(g.val x,t),(mem_change _ _ _ _).mpr hx⟩⟩
  one_smul a := Subtype.ext (one_smul _ a.val)
  mul_smul g h a := Subtype.ext (mul_smul g h a.val)

def copyAt (i : κ) : α ↪ κ×α :=
  ⟨fun x=>(i,x),fun _ _ h=>congrArg Prod.snd h⟩

noncomputable def occupied (a : DecorationGraph (κ×α) T) : Finset κ := by
  classical exact a.graph.image (fun p=>p.1.1)

theorem mem_occupied_iff (a : DecorationGraph (κ×α) T) (i : κ) :
    i∈a.occupied ↔ ∃x t,((i,x),t)∈a.graph := by
  classical
  constructor
  · intro h
    obtain ⟨⟨⟨j,x⟩,t⟩,hh,eq⟩ := mem_image.mp h
    subst i
    exact ⟨x,t,hh⟩
  · rintro ⟨x,t,h⟩
    exact mem_image_of_mem _ h

noncomputable def bank (a : DecorationGraph (κ×α) T) : OccupiedCopies κ (Positive α T) :=
  ⟨a.occupied,fun i=>⟨a.slice (copyAt i.val),by
    obtain ⟨x,t,h⟩ := (mem_occupied_iff _ _).mp i.property
    exact ⟨(x,t),(mem_slice _ _ _ _).mpr h⟩⟩⟩

theorem bank_wt (a : DecorationGraph (κ×α) T) (w : T→ℕ) :
    (∑i : a.occupied,((a.bank.decorations i).val.wt w))=a.wt w := by
  classical
  have row (i : κ) : (a.slice (copyAt i)).wt w=∑p∈a.graph with p.1.1=i,w p.2 := by
    rw [wt_slice_filter]
    have iff (p : (κ×α)×T) : p.1∈Set.range (copyAt i) ↔ p.1.1=i := by
      rcases p with ⟨⟨j,x⟩,t⟩
      exact ⟨fun ⟨_,h⟩=>(congrArg Prod.fst h).symm,fun h=>⟨x,by change j=i at h; subst j; rfl⟩⟩
    simp only [iff]
  change (∑i : a.occupied,(a.slice (copyAt i.val)).wt w)=_
  rw [Finset.sum_coe_sort (s:=a.occupied) (f:=fun i=>(a.slice (copyAt i)).wt w)]
  simp_rw [row]
  exact sum_fiberwise_of_maps_to (s:=a.graph) (t:=a.occupied) (g:=fun p=>p.1.1)
    (fun p hp=>mem_image_of_mem _ hp) (fun p=>w p.2)

private def positiveToOrbit (H : Subgroup (Equiv.Perm α)) :
    orbitRel.Quotient H (Positive α T)→Orbits H T :=
  Quotient.map Subtype.val (by intro a b h; obtain ⟨g,hg⟩ := h; exact ⟨g,congrArg Subtype.val hg⟩)

private theorem positiveToOrbit_injective (H : Subgroup (Equiv.Perm α)) :
    Function.Injective (positiveToOrbit (T:=T) H) := by
  intro a b he
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g,hg⟩ := Quotient.exact he
      exact Quotient.sound ⟨g,Subtype.ext hg⟩

theorem copies_series (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) (pos : ∀t,0<w t)
    {z : ℝ} (hz : 0≤z) (hz1 : z<1) (small : Series H w z) :
    Series (cellularCopies H) w z := by
  classical
  let P := orbitRel.Quotient H (Positive α T)
  let d (q : P) := orbitWt H w (positiveToOrbit H q)
  let b (q : P) := z^(d q)
  have bd (q : P) : 0<d q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      obtain ⟨x,hx⟩ := a.property
      exact Finset.sum_pos' (f:=fun p : α×T=>w p.2) (fun _ _=>Nat.zero_le _) ⟨x,hx,pos x.2⟩
  have cap (q : P) : b q≤z := by
    calc b q ≤ z^1 := pow_le_pow_of_le_one hz hz1.le (bd q)
         _ = _ := pow_one _
  have sumb : Summable b := small.comp_injective (positiveToOrbit_injective H)
  have bankSeries := multiset_weight_summable hz hz1 (fun i=>pow_nonneg hz (d i)) cap sumb
  let J := cellularCopies H
  let code (o : Orbits J T) := wreathOrbitInventory H o.out.bank
  have inj : Function.Injective code := by
    intro a b he
    obtain ⟨s,hs,moves,aligned⟩ := (ordinary_wreath_match_iff_inventory (G:=H) b.out.bank a.out.bank).mpr he.symm
    let g : J := ⟨wreathDomainPermutation H s moves,⟨s,moves,rfl⟩⟩
    have move : g • b.out=a.out := by
      apply (change_ext g.val _ _).mpr
      rintro ⟨i,x⟩ t
      by_cases hi : i∈b.out.occupied
      · have m := congrArg Subtype.val (aligned ⟨i,hi⟩)
        exact (mem_slice _ _ _ _).symm.trans (((change_ext (moves i).val _ _).mp m x t).trans (mem_slice _ _ _ _))
      · have empty := not_iff_not.mpr (hs i)
        exact ⟨fun h=>False.elim (hi ((mem_occupied_iff _ _).mpr ⟨x,t,h⟩)),
          fun h=>False.elim ((empty.mp hi) ((mem_occupied_iff _ _).mpr ⟨(moves i).val x,t,h⟩))⟩
    exact eq_of_out_smul g move
  refine (bankSeries.comp_injective inj).congr (fun o=>?_)
  change (wreathOrbitInventory H o.out.bank).prod (fun t k=>b t^k)=_
  rw [wreathInventory_prod]
  change (∏i : o.out.occupied,z^((o.out.bank.decorations i).val.wt w))=_
  rw [prod_pow_eq_pow_sum,bank_wt,wt_out]

/-- Every *actual* finite derivation from finite domains by disjoint
products, unrestricted countable symmetric copies, conjugation and
supergroups preserves ordinary summability. This is the entire analytic
content of §8 after the quoted structural classification. -/
theorem cellular_series {H : Subgroup (Equiv.Perm α)} (C : CellularGenerated H)
    (w : T→ℕ) (pos : ∀t,0<w t) {z : ℝ} (hz : 0≤z) (hz1 : z<1)
    (base : Summable (fun t=>z^(w t))) : Series H w z := by
  induction C with
  | finite K => exact finite_series K w hz base
  | sum _ _ a b => exact sum_series _ _ w hz a b
  | copies _ a => exact copies_series _ w pos hz hz1 a
  | conjugate e _ a => exact conjugate_series _ e w z a
  | supergroup le _ a => exact super_series le w z a

end DecorationGraph
#print axioms wreathInventory_prod
#print axioms DecorationGraph.copies_series
#print axioms DecorationGraph.cellular_series
end KiwiLean.R418

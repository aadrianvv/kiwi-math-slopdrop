import KiwiLean.R418.EndlessTriviality
import KiwiLean.R418.SetIndiscernible
import KiwiLean.R418.IntrinsicTranspositionFibres
import KiwiLean.R418.PointPairWitness
import Mathlib.Logic.Equiv.Fintype

/-! A true structural consequence of the finite-growth singleton theorem: a set
indiscernible over each external *individual real* already supports its entire
symmetric group in the closed action. In particular any transposition-free reduced
core must have an external real contact on every infinite indiscernible set. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter
universe u
variable {α:Type u}

private theorem inject_sum {B C T:Type*} (p:B↪T) (q:C↪T)
    (apart:∀i j,p i≠q j):Function.Injective (Sum.elim (p:B→T) (q:C→T)) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (p.injective h)
  · exact (apart i j h).elim
  · exact (apart j i h.symm).elim
  · exact congrArg Sum.inr (q.injective h)

/-- Changing the indexing order is legitimate *separately* for each comparison.
Disjoint finite lists can simultaneously be enumerated as two increasing intervals
inside a single endless integer-indexed row of distinct elements of A. -/
private theorem match_disjoint_over_singles [Infinite α] (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A]
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (ind:SetIndiscernible G A ∅) (D:Finset α) (each:∀x∈D,SetIndiscernible G A {x})
    {n:ℕ} (p q:Fin n↪A) (apart:∀i j,p i≠q j):MatchOrbit G D (Subtype.val∘p) (Subtype.val∘q) := by
  classical
  let l:Fin n↪oℤ:=OrderEmbedding.ofStrictMono (fun i:Fin n=>(i.val:ℤ)) (fun _ _ h=>Int.ofNat_lt.mpr h)
  let r:Fin n↪oℤ:=OrderEmbedding.ofStrictMono (fun i:Fin n=>(n:ℤ)+i.val) (fun i j h=>show (n:ℤ)+i.val < (n:ℤ)+j.val from Int.add_lt_add_left (Int.ofNat_lt.mpr h) _)
  let base:ℤ↪A:=(⟨Encodable.encode,Encodable.encode_injective⟩:ℤ↪ℕ).trans (Infinite.natEmbedding A)
  let indices:=Sum.elim (l:Fin n→ℤ) (r:Fin n→ℤ)
  have no (i j:Fin n):l i≠r j:=by
    change (i.val:ℤ)≠(n:ℤ)+j.val; omega
  obtain ⟨σ,align⟩:=Equiv.Perm.exists_extending_pair (base∘indices) (Sum.elim (p:Fin n→A) (q:Fin n→A))
    (base.injective.comp (inject_sum l.toEmbedding r.toEmbedding no)) (inject_sum p q apart)
  let J:=base.trans σ.toEmbedding
  let I:ℤ→α:=Subtype.val∘J
  have idx (E:Finset α) (h:SetIndiscernible G A E): OrbitIndiscernibleOn G I Set.univ E:=
    fun m f g _ _=>h m (f.toEmbedding.trans J) (g.toEmbedding.trans J)
  have endrow:Endless (Set.univ:Set ℤ):=⟨Set.univ_nonempty,fun x _=>
    ⟨⟨x-1,Set.mem_univ _,by omega⟩,⟨x+1,Set.mem_univ _,by omega⟩⟩⟩
  have h:=finite_labelled_liminf_endless_trivial G oligo low I (idx _ ind) Set.univ endrow D (fun x hx=>idx _ (each x hx))
  have a:I∘l=Subtype.val∘p:=funext (fun i=>congrArg Subtype.val (align (.inl i)))
  have b:I∘r=Subtype.val∘q:=funext (fun i=>congrArg Subtype.val (align (.inr i)))
  simpa only [a,b] using h n l r (fun _=>Set.mem_univ _) (fun _=>Set.mem_univ _)

/-- Genuine *unordered* indiscernible-triviality over every finite set. Arbitrary
overlapping lists pass through a fresh common intermediate list. -/
theorem finite_rate_joint_set_indiscernibility [Infinite α] (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A]
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (ind:SetIndiscernible G A ∅) (D:Finset α) (each:∀x∈D,SetIndiscernible G A {x}):
    SetIndiscernible G A D := by
  classical
  intro n p q
  let bad:=univ.map p∪univ.map q
  let U:=((bad:Set A)ᶜ: Set A)
  let : Infinite U:=bad.finite_toSet.infinite_compl.to_subtype
  let spare:Fin n↪U:=Fin.valEmbedding.trans (Infinite.natEmbedding U)
  let z:=spare.trans (Function.Embedding.subtype _)
  have pz (i j:Fin n):p i≠z j:=fun e=>(spare j).property (show z j∈bad by rw [←e]; exact mem_union_left _ (mem_map_of_mem p (mem_univ i)))
  have qz (i j:Fin n):q i≠z j:=fun e=>(spare j).property (show z j∈bad by rw [←e]; exact mem_union_right _ (mem_map_of_mem q (mem_univ i)))
  exact (match_disjoint_over_singles G A oligo low ind D each p z pz).trans
    (match_disjoint_over_singles G A oligo low ind D each q z qz).symm

/-- Independent symmetric action on the *actual* set fixing its entire complement,
not merely setwise extension of a permutation which is free outside the set. -/
theorem indiscernible_set_supports_symmetric [Infinite α] (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A]
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (ind:SetIndiscernible G A ∅) (ext:∀x∉A,SetIndiscernible G A {x}) (p:Equiv.Perm A):
    p.viaEmbedding (Function.Embedding.subtype _)∈finiteAgreementClosure G := by
  classical
  intro F
  let inc:A↪α:=Function.Embedding.subtype _
  let B:=F.preimage inc inc.injective.injOn
  let D:=F.filter (fun x=>x∉A)
  let a:=B.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (·∈B))
  let m:=finite_rate_joint_set_indiscernibility G A oligo low ind D (fun x hx=>ext _ (mem_filter.mp hx).2) _ a (a.trans p.toEmbedding)
  obtain ⟨g,hg,fg,move⟩:=m
  refine ⟨g,hg,fun x hx=>?_⟩
  by_cases xd:x∈A
  · let t:A:=⟨x,xd⟩
    let s:B:=⟨t,mem_preimage.mpr hx⟩
    have e:a (B.equivFin s)=t:=congrArg Subtype.val (B.equivFin.symm_apply_apply s)
    have h:=move (B.equivFin s)
    change g (a (B.equivFin s)).val=(p (a (B.equivFin s))).val at h
    rw [e] at h
    exact h.trans (p.viaEmbedding_apply inc t).symm
  · exact (fg _ (mem_filter.mpr ⟨hx,xd⟩)).trans
      (p.viaEmbedding_apply_of_notMem inc x (by rintro ⟨t,eq⟩; exact xd (eq ▸ t.property))).symm

#print axioms finite_rate_joint_set_indiscernibility
#print axioms indiscernible_set_supports_symmetric
end KiwiLean.R418.CanonicalLayers

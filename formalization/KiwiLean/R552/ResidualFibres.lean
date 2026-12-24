import KiwiLean.R552.ExposureIncidence
import KiwiLean.R552.ResidualCell

/-! # The actual surviving block fibres

Restrict the common-edge graph to any good vertex set. Its polynomial
factors into rectangular graphs, each missing at most r incidences per
vertex even after restriction.
-/

set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
namespace KiwiLean.R552.Profile.Fibres

variable {q d r : ℕ} (U : Finset (BlockVertices q d)) (i : Fin q)

def side (f : Fin d → (Fin d ⊕ Fin d)) : Finset (Fin d) :=
  univ.filter fun a => (i,f a) ∈ U

abbrev Left := side U i Sum.inl
abbrev Right := side U i Sum.inr

abbrev index (v : ↥U) : Fin q := v.val.1

def pack : (↥(Left U i) ⊕ ↥(Right U i)) → {v : ↥U // index U v = i}
  | .inl a => ⟨⟨(i,Sum.inl a.1),(mem_filter.mp a.2).2⟩,rfl⟩
  | .inr a => ⟨⟨(i,Sum.inr a.1),(mem_filter.mp a.2).2⟩,rfl⟩

def equiv : (↥(Left U i) ⊕ ↥(Right U i)) ≃ {v : ↥U // index U v = i} := by
  refine Equiv.ofBijective (pack U i) ⟨?_,?_⟩
  · rintro (a | a) (b | b) he <;>
      apply_fun (fun p : {v : ↥U // index U v = i} => p.1.1.2) at he
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · nomatch he
    · nomatch he
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
  · rintro ⟨⟨⟨j,a | a⟩,ha⟩,hj⟩
    · change j = i at hj
      subst j
      exact ⟨Sum.inl ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,rfl⟩
    · change j = i at hj
      subst j
      exact ⟨Sum.inr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,rfl⟩

theorem side_total :
    ∑ i, ((Left U i).card + (Right U i).card) = U.card := by
  have hh := card_eq_sum_card_fiberwise (s := (univ : Finset ↥U))
    (t := (univ : Finset (Fin q))) (f := index U) (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_coe] at hh
  refine Eq.trans ?_ hh.symm
  apply sum_congr rfl
  intro i _
  have he := Fintype.card_congr (equiv U i)
  rwa [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Fintype.card_subtype] at he

theorem side_lower (hu : Fintype.card (BlockVertices q d) ≤ U.card + 8*r)
    {f : Fin d → Fin d ⊕ Fin d} (hf : Function.Injective f) :
    d ≤ (side U i f).card + 8*r := by
  have he : (side U i f)ᶜ.card ≤ Uᶜ.card := by
    refine card_le_card_of_injOn (fun a => (i,f a)) ?_ ?_
    · intro a ha
      exact mem_compl.mpr fun h => mem_compl.mp ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact fun _ _ _ _ h => hf (congrArg Prod.snd h)
  rw [card_compl,Fintype.card_fin,card_compl] at he
  omega

variable (G : SimpleGraph (BlockVertices q d))

def common := (G ⊓ blockGraph q d).induce (U : Set (BlockVertices q d))

def piece := (common U G).induce {v | index U v = i}

def rectangle := (piece U i G).comap (equiv U i)

theorem product :
    inducedPolynomial (G ⊓ blockGraph q d) U = ∏ i, matchingPolynomial (rectangle U i G) := by
  let : Fintype ↥U := Fintype.ofFinite _
  have hh : ∀ ⦃x y⦄, (common U G).Adj x y → index U x = index U y :=
    fun _ _ h => h.2.1
  have he := matchingPolynomial_fibres q (common U G) (index U) hh
  refine Eq.trans he (prod_congr rfl (fun i _ => ?_))
  exact (@matchingPolynomial_iso _ _ _ (Fintype.ofFinite _) _ _
    (SimpleGraph.Iso.comap (equiv U i) (piece U i G))).symm

theorem near (hu : ∀ v ∈ U, v ∉ bad G (blockGraph q d) r) :
    Near (rectangle U i G) r := by
  have ht (a : ↥(Left U i)) := hu _ (mem_filter.mp a.2).2
  have ht' (b : ↥(Right U i)) := hu _ (mem_filter.mp b.2).2
  refine ⟨?_,fun a => ?_,fun b => ?_⟩
  · rintro (a | a) (b | b) he
    · have h : (blockGraph q d).Adj (i,Sum.inl a.val) (i,Sum.inl b.val) := he.2
      simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at h
    · simp [completeBipartiteGraph_adj]
    · simp [completeBipartiteGraph_adj]
    · have h : (blockGraph q d).Adj (i,Sum.inr a.val) (i,Sum.inr b.val) := he.2
      simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at h
  · exact few_missed (ht a) (fun b : ↥(Right U i) => (i,Sum.inr b.val))
      (fun _ _ he => Subtype.ext (Sum.inr.inj (congrArg Prod.snd he)))
      (fun _ => ⟨rfl,by simp [completeBipartiteGraph_adj]⟩)
  · have hh := few_missed (ht' b) (fun a : ↥(Left U i) => (i,Sum.inl a.val))
      (fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Prod.snd he)))
      (fun _ => ⟨rfl,by simp [completeBipartiteGraph_adj]⟩)
    refine le_trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight ?_))) hh
    exact fun _ => not_congr ((G ⊓ blockGraph q d).adj_comm _ _)

#print axioms product
#print axioms near
end KiwiLean.R552.Profile.Fibres

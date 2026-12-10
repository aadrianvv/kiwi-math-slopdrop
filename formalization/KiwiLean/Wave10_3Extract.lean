import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Wave 10.3: disjoint blocks for frequent coefficient values. -/
namespace KiwiLean.Wave10_3Extract
open Finset

/-- Distinct values with sufficiently large fibers supply disjoint independent
coordinate blocks. The selected coordinates keep their exact coefficients. -/
theorem exists_block_embedding {A I W : Type*} [Fintype A] [DecidableEq W]
    (v : A → W) (b : I ↪ W) (n k : ℕ)
    (h : ∀ i, n*k ≤ ((univ : Finset A).filter (fun a => v a = b i)).card) :
    ∃ e : I × Fin n × Fin k ↪ A, ∀ i j t, v (e (i,j,t)) = b i := by
  let S (i : I) := (univ : Finset A).filter (fun a => v a = b i)
  let pick (i : I) (j : Fin n × Fin k) : S i :=
    (Finset.equivFin (S i)).symm (Fin.castLEEmb (h i) (finProdFinEquiv j))
  have hp (i : I) : Function.Injective (pick i) :=
    (Finset.equivFin (S i)).symm.injective.comp
      ((Fin.castLEEmb (h i)).injective.comp finProdFinEquiv.injective)
  have he (i : I) (j : Fin n × Fin k) : v (pick i j).val = b i :=
    (Finset.mem_filter.mp (pick i j).property).2
  let e : I × Fin n × Fin k ↪ A :=
    ⟨fun z => (pick z.1 z.2).val, by
      rintro ⟨i,u⟩ ⟨j,t⟩ h'
      have hi : i = j := b.injective ((he i u).symm.trans ((congrArg v h').trans (he j t)))
      subst j
      exact Prod.ext rfl (hp i (Subtype.ext h'))⟩
  exact ⟨e,fun i j t => he i (j,t)⟩

/-- If all retained coordinates take values in T, collision energy of the
full family is at least (retained mass)^2 / |T|, cleared of denominators. -/
theorem multiplicity_collision_bound {A W : Type*} [Fintype A] [DecidableEq W]
    (v : A → W) (S : Finset A) (T : Finset W)
    (h : ∀ a ∈ S, v a ∈ T) :
    S.card ^ 2 ≤ T.card *
      ((univ : Finset (A × A)).filter (fun z => v z.1 = v z.2)).card := by
  classical
  let c (y : W) := (S.filter (fun a => v a = y)).card
  have hc : S.card = ∑ y ∈ T, c y := Finset.card_eq_sum_card_fiberwise h
  have hC : ∑ y ∈ T, c y ^ 2 ≤
      ((univ : Finset (A × A)).filter (fun z => v z.1 = v z.2)).card := by
    let P := (S ×ˢ S).filter (fun z => v z.1 = v z.2)
    calc
      _ = ∑ y ∈ T, (P.filter (fun z => v z.1 = y)).card := by
        apply sum_congr rfl
        intro y _
        have hy : P.filter (fun z => v z.1 = y) =
            (S.filter (fun a => v a = y)) ×ˢ (S.filter (fun a => v a = y)) := by
          ext z
          simp only [P,mem_filter,mem_product]
          constructor
          · rintro ⟨⟨⟨ha,hb⟩,he⟩,hv⟩
            exact ⟨⟨ha,hv⟩,⟨hb,he.symm.trans hv⟩⟩
          · rintro ⟨⟨ha,hea⟩,⟨hb,heb⟩⟩
            exact ⟨⟨⟨ha,hb⟩,hea.trans heb.symm⟩,hea⟩
        rw [hy,card_product,pow_two]
      _ = P.card := (Finset.card_eq_sum_card_fiberwise (f := fun z : A×A => v z.1)
        (fun z hz => h z.1 (mem_product.mp (mem_filter.mp hz).1).1)).symm
      _ ≤ _ := card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
  rw [hc]
  exact (sq_sum_le_card_mul_sum_sq (s:=T) (f:=c)).trans (Nat.mul_le_mul_left _ hC)

#print axioms multiplicity_collision_bound
/-- A chosen injection splits the original coordinate set into selected indices
and the actual complement, without changing coordinate labels. -/
noncomputable def splitEmbedding {A B : Type*} (e : B ↪ A) :
    B ⊕ {a : A // a ∉ Set.range e} ≃ A := by
  classical
  exact ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun a => a ∈ Set.range e))

@[simp] theorem splitEmbedding_inl {A B : Type*} (e : B ↪ A) (b : B) :
    splitEmbedding e (Sum.inl b) = e b := by rfl

@[simp] theorem splitEmbedding_inr {A B : Type*} (e : B ↪ A)
    (a : {a : A // a ∉ Set.range e}) : splitEmbedding e (Sum.inr a) = a.val := by rfl

/-- Exact factorization of additive statistics and sampling mass under a
reindexing into a selected block and its complement. -/
theorem split_samples {A B C R G : Type*} [Fintype A] [Fintype B] [Fintype C]
    [CommMonoid R] [AddCommMonoid G] (e : B ⊕ C ≃ A)
    (w : A → Ω → R) (v : A → Ω → G) (s : B → Ω) (t : C → Ω) :
    let a : A → Ω := fun i => Sum.elim s t (e.symm i)
    ((∏ i, w i (a i)) = (∏ j, w (e (Sum.inl j)) (s j)) * ∏ j, w (e (Sum.inr j)) (t j)) ∧
    ((∑ i, v i (a i)) = (∑ j, v (e (Sum.inl j)) (s j)) + ∑ j, v (e (Sum.inr j)) (t j)) := by
  dsimp only
  constructor
  · rw [← Equiv.prod_comp e]
    simp [Fintype.prod_sum_type]
  · rw [← Equiv.sum_comp e]
    simp [Fintype.sum_sum_type]

#print axioms split_samples
/-- If a value is rare when its fiber has fewer than K samples, the total
number of rare coordinates is at most K times the number of possible values. -/
theorem rare_count_le {A W : Type*} [Fintype A] [Fintype W] [DecidableEq W]
    (v : A → W) (K : ℕ) :
    ((univ : Finset A).filter (fun a =>
      ((univ : Finset A).filter (fun b => v b = v a)).card < K)).card ≤
      Fintype.card W * K := by
  classical
  let c (y : W) := ((univ : Finset A).filter (fun b => v b = y)).card
  let R := (univ : Finset A).filter (fun a => c (v a) < K)
  change R.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (s:=R) (t:=(univ : Finset W))
    (f:=v) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _y : W, K := by
      apply sum_le_sum
      intro y _
      by_cases hy : c y < K
      · exact le_trans (card_le_card fun a ha =>
          mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩) hy.le
      · have hz : R.filter (fun a => v a = y) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨hr,ha⟩ := mem_filter.mp ha
          have hlt : c (v a) < K := (mem_filter.mp hr).2
          exact hy (ha ▸ hlt)
        simp [hz]
    _ = _ := by simp

#print axioms rare_count_le
/-- A basis of the span of frequent values can be chosen from those values,
so the basis directions themselves have the required multiplicities. -/
theorem exists_basis_from_values {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] [Finite W] (T : Set W) :
    ∃ r : ℕ, ∃ B : Module.Basis (Fin r) F (Submodule.span F T),
        ∀ i, (B i : W) ∈ T := by
  classical
  let L := Submodule.span F T
  let S : Set L := {w | (w : W) ∈ T}
  have eq : Subtype.val '' S = T := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,Submodule.subset_span hx⟩,hx,rfl⟩
  have hs : ⊤ ≤ Submodule.span F S := le_of_eq
    (((Submodule.span_val_image_eq_iff L S).mp (by rw [eq])).symm)
  let B := Module.Basis.ofSpan hs
  have sub := Module.Basis.ofSpan_subset hs
  let s := (linearIndepOn_empty F (id : L → L)).extend (Set.empty_subset S)
  let : Fintype s := Fintype.ofFinite _
  let e := Fintype.equivFin s
  refine ⟨_,B.reindex e,?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  exact sub (Set.mem_range_self _)

#print axioms exists_basis_from_values
/-- Under the actual basis chart, adding repeated directions is exactly
the joint coordinate sum appearing in the finite mixing theorem. -/
theorem basis_block_coordinates {F W I : Type*} [Field F] [AddCommGroup W]
    [Module F W] [Fintype I] (B : Module.Basis I F W) (n k : ℕ)
    (x : I → Fin n → Fin k → F) :
    B.equivFun (∑ t : I × Fin n × Fin k, x t.1 t.2.1 t.2.2 • B t.1) =
      fun i => ∑ j : Fin n, ∑ a : Fin k, x i j a := by
  apply B.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_smul]

#print axioms basis_block_coordinates
#print axioms exists_block_embedding
end KiwiLean.Wave10_3Extract

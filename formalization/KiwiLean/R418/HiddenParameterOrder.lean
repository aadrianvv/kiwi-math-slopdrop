import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Hom.Set

/-! R418 §6: explicit lower bound forced by a parameter-defined order
on an indiscernible set. There is no assumption about orbit growth or
separation of the independent orders. The parameters may coincide with
each other, with chosen points, and across the different copies. -/
namespace KiwiLean.R418
open Finset

/-- Extend the distinct entries of an arbitrary (possibly repeated)
finite tuple to an injective q-tuple, then keep the q-valued address of
every original slot. Choices need not be equivariant. -/
theorem repeated_tuple_key_bound {α G W τ : Type*} [Group G] [MulAction G α]
    [Infinite α] [Fintype τ] {q : ℕ} (size : Fintype.card τ = q)
    [Finite (TupleOrbits G α q)] (row : W → τ → α)
    (apart : ∀ a b (g : G), (∀ j, g • row a j = row b j) → a=b) :
    Nat.card W ≤ Nat.card (TupleOrbits G α q) * q^q := by
  classical
  let S (w : W) := univ.image (row w)
  have cap (w : W) : (S w).card ≤ q := (card_image_le (s := univ) (f := row w)).trans (by simpa only [card_univ] using size.le)
  choose U includes hu using fun w => Infinite.exists_superset_card_eq (S w) q (cap w)
  let e (w : W) := (U w).equivFinOfCardEq (hu w)
  let u (w : W) : Fin q ↪ α := (e w).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U w))
  let addr (w : W) (j : τ) : Fin q := e w ⟨row w j,includes w (mem_image_of_mem (row w) (mem_univ j))⟩
  have atAddr (w : W) (j : τ) : u w (addr w j) = row w j :=
    congrArg Subtype.val ((e w).symm_apply_apply _)
  let key (w : W) : TupleOrbits G α q × (τ → Fin q) := (Quotient.mk _ (u w),addr w)
  have inj : Function.Injective key := by
    intro a b hab
    have H : Quotient.mk (MulAction.orbitRel G (Fin q ↪ α)) (u b) = Quotient.mk _ (u a) := (congrArg Prod.fst hab).symm
    obtain ⟨g,hg⟩ := Quotient.exact H
    have ix : addr a = addr b := congrArg Prod.snd hab
    apply apart a b g
    intro j
    rw [← atAddr a j,← atAddr b j,←ix]
    exact DFunLike.congr_fun hg _
  calc Nat.card W ≤ Nat.card (TupleOrbits G α q × (τ → Fin q)) := Nat.card_le_card_of_injective key inj
       _ = Nat.card (TupleOrbits G α q) * q^q := by rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := τ),size]

private theorem eq_of_same_pullback_order {m : ℕ} (f g : Equiv.Perm (Fin m))
    (rows : ∀ i j, f i < f j ↔ g i < g j) : f=g := by
  let h := g ∘ f.symm
  have mono : StrictMono h := by
    intro i j hij
    exact (rows (f.symm i) (f.symm j)).mp (by simpa only [f.apply_symm_apply] using hij)
  have hr : Set.range h = Set.range (id : Fin m → Fin m) :=
    (g.surjective.comp f.symm.surjective).range_eq.trans Function.surjective_id.range_eq.symm
  have hh : h = id := mono.eq_of_range_eq strictMono_id hr
  apply Equiv.ext
  intro i
  have v := congrFun hh (f i)
  simpa only [h,Function.comp_apply,f.symm_apply_apply,id_eq] using v.symm

/-- Interpret a genuine first-order formula with k parameter slots and
two singleton variable slots (false=left, true=right). -/
def comparisonAt {α : Type*} (G : Subgroup (Equiv.Perm α)) {k : ℕ}
    (φ : (actionLanguage G).Formula (Fin k ⊕ Bool)) (b : Fin k → α) (x y : α) : Prop :=
  φ.Realize (Sum.elim b (fun t => cond t y x))

theorem comparisonAt_transport {α : Type*} (G : Subgroup (Equiv.Perm α)) {k : ℕ}
    (φ : (actionLanguage G).Formula (Fin k ⊕ Bool)) (b : Fin k → α) (x y : α) (g : G) :
    comparisonAt G φ (g.val ∘ b) (g.val x) (g.val y) ↔ comparisonAt G φ b x y := by
  let v : Fin k ⊕ Bool → α := Sum.elim b (fun t => cond t y x)
  have he : (actionLanguageEquiv G g) ∘ v = Sum.elim (g.val ∘ b) (fun t => cond t (g.val y) (g.val x)) := by
    funext j
    rcases j with i|u
    · rfl
    · cases u <;> rfl
  have H := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv G g) φ (v := v)
  rw [he] at H
  exact H

/-- A parameter-defined order on a freely reorderable set gives exactly
the obstruction used in the quotient stability proof: for q=m(1+k),
(m!)^m ≤ F_q q^q for the genuine distinct-tuple orbit count F_q. -/
theorem hidden_parameter_order_bound {α : Type*} [Infinite α] (G : Subgroup (Equiv.Perm α))
    {m k : ℕ} [Finite (TupleOrbits G α (m*(1+k)))] (b : Fin k → α) (t : Fin m → α)
    (φ : (actionLanguage G).Formula (Fin k ⊕ Bool))
    (sorted : ∀ i j, comparisonAt G φ b (t i) (t j) ↔ i < j)
    (freely : ∀ σ : Equiv.Perm (Fin m), MatchOrbit G ∅ t (t ∘ σ)) :
    m.factorial^m ≤ Nat.card (TupleOrbits G α (m*(1+k))) * (m*(1+k))^(m*(1+k)) := by
  classical
  have realize (σ : Equiv.Perm (Fin m)) : ∃ g : G, ∀ i, g.val (t (σ i)) = t i := by
    obtain ⟨g,hg,_,hg'⟩ := freely σ.symm
    exact ⟨⟨g,hg⟩,fun i => by simpa only [Function.comp_apply,σ.symm_apply_apply] using hg' (σ i)⟩
  choose act hact using realize
  let tag (σ : Equiv.Perm (Fin m)) := (act σ).val ∘ b
  have decode (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
      comparisonAt G φ (tag σ) (t i) (t j) ↔ σ i < σ j := by
    have H := comparisonAt_transport G φ b (t (σ i)) (t (σ j)) (act σ)
    rw [hact,hact] at H
    exact H.trans (sorted _ _)
  let row (u : Fin m → Equiv.Perm (Fin m)) : (Fin m ⊕ (Fin m × Fin k)) → α :=
    Sum.elim t (fun p => tag (u p.1) p.2)
  have apart (u v : Fin m → Equiv.Perm (Fin m)) (g : G) (hg : ∀ j, g • row u j = row v j) : u=v := by
    have fix (i : Fin m) : g.val (t i) = t i := hg (Sum.inl i)
    have transports (r : Fin m) : g.val ∘ tag (u r) = tag (v r) := funext (fun j => hg (Sum.inr (r,j)))
    funext r
    apply eq_of_same_pullback_order
    intro i j
    have H := comparisonAt_transport G φ (tag (u r)) (t i) (t j) g
    rw [transports,fix,fix] at H
    exact (decode (u r) i j).symm.trans (H.symm.trans (decode (v r) i j))
  have size : Fintype.card (Fin m ⊕ (Fin m × Fin k)) = m*(1+k) := by simp [Nat.mul_add]
  have bound := repeated_tuple_key_bound (G := G) size row apart
  rw [Nat.card_eq_fintype_card (α := Fin m → Equiv.Perm (Fin m)),Fintype.card_fun,Fintype.card_perm,Fintype.card_fin] at bound
  exact bound

#print axioms repeated_tuple_key_bound
#print axioms hidden_parameter_order_bound
end KiwiLean.R418

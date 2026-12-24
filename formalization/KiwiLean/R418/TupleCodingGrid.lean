import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension
import Mathlib.Data.Fintype.CardEmbedding

/-! R418 §2. Distinct tuples, not tuples with repetitions, exhibit the
superfactorial obstruction from BL's relational coding tables. Anchor
entries need not be distinct from each other or any cell. -/
namespace KiwiLean.R418
open Finset

/-- Once a finite anchor list is fixed coordinate by coordinate, each
remaining cell of a rigid palette supplies a distinguishable entry of a
distinct tuple. Only its genuinely distinct anchor entries are paid. -/
theorem anchored_cell_orbit_count {α : Type*} (G : Subgroup (Equiv.Perm α)) (D C : Finset α)
    {n : ℕ} (size : D.card ≤ n) [Finite (TupleOrbits G α n)]
    (rigid : ∀ g : G, (∀ a ∈ D, g.val a = a) → ∀ x ∈ C, ∀ y ∈ C, g.val x=y → x=y) :
    (C.card-n)^(n-D.card) ≤ Nat.card (TupleOrbits G α n) := by
  classical
  let r := n-D.card
  let P := C\D
  let W := Fin r ↪ P
  let row (w : W) : (D ⊕ Fin r) → α := Sum.elim Subtype.val (fun i => (w i).val)
  have inj (w : W) : Function.Injective (row w) := by
    rintro (a|i) (b|j) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · change a.val=(w j).val at e
      exact False.elim ((mem_sdiff.mp (w j).property).2 (e ▸ a.property))
    · change (w i).val = b.val at e
      exact False.elim ((mem_sdiff.mp (w i).property).2 (e.symm ▸ b.property))
    · exact congrArg Sum.inr (w.injective (Subtype.ext e))
  have eqsize : Fintype.card (D ⊕ Fin r) = n := by simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]; dsimp [r]; omega
  let e := (Fintype.equivFinOfCardEq eqsize).symm
  let word (w : W) : Fin n ↪ α := e.toEmbedding.trans ⟨row w,inj w⟩
  let key (w : W) : TupleOrbits G α n := Quotient.mk _ (word w)
  have keyinj : Function.Injective key := by
    intro u v eq
    obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel G (Fin n ↪ α)) (word v) = Quotient.mk _ (word u) from eq.symm)
    have trans (z : D ⊕ Fin r) : g.val (row u z) = row v z := by
      have H : g.val (row u (e (e.symm z))) = row v (e (e.symm z)) := DFunLike.congr_fun hg (e.symm z)
      simpa only [e.apply_symm_apply] using H
    have fix (x : α) (hx : x∈D) : g.val x=x := trans (Sum.inl ⟨x,hx⟩)
    apply Function.Embedding.ext
    intro j
    apply Subtype.ext
    exact rigid g fix _ (mem_sdiff.mp (u j).property).1 _ (mem_sdiff.mp (v j).property).1 (trans (Sum.inr j))
  have card : Nat.card W = P.card.descFactorial r := by
    rw [Nat.card_eq_fintype_card]
    simp only [W,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin]
  have pool : C.card ≤ P.card+D.card := Finset.card_le_card_sdiff_add_card
  calc (C.card-n)^(n-D.card) ≤ (P.card+1-r)^r := Nat.pow_le_pow_left (by dsimp [r]; omega) _
       _ ≤ P.card.descFactorial r := Nat.pow_sub_le_descFactorial _ _
       _ = Nat.card W := card.symm
       _ ≤ Nat.card (TupleOrbits G α n) := Nat.card_le_card_of_injective key keyinj

abbrev GridVariables (p a b : ℕ) := Fin p ⊕ (Fin a ⊕ (Fin b ⊕ Unit))

def gridTuple {α : Type*} {p a b : ℕ} (params : Fin p → α) (left : Fin a → α) (right : Fin b → α) (cell : α) :
    GridVariables p a b → α := Sum.elim params (Sum.elim left (Sum.elim right (fun _ => cell)))

/-- A literal finite instance of unary-valued tuple coding in the
canonical structure, as delivered by failures of monadic NIP. -/
structure FormulaGrid {α : Type*} (G : Subgroup (Equiv.Perm α)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (GridVariables p a b)) (m : ℕ) where
  params : Fin p → α
  left : Fin m → Fin a → α
  right : Fin m → Fin b → α
  cell : Fin m × Fin m → α
  detects : ∀ (i j : Fin m) (z : Fin m × Fin m),
    φ.Realize (gridTuple params (left i) (right j) (cell z)) ↔ z=(i,j)

/-- At least (m²-n)^(n-d) actual injective n-tuple orbits, with
d ≤ p + m(a+b) the number of distinct anchors. -/
theorem formula_grid_tuple_bound {α : Type*} (G : Subgroup (Equiv.Perm α)) {p a b m n : ℕ}
    {φ : (actionLanguage G).Formula (GridVariables p a b)} (grid : FormulaGrid G φ m)
    (room : p+m*(a+b) ≤ n) [Finite (TupleOrbits G α n)] :
    ∃ d ≤ p+m*(a+b), (m^2-n)^(n-d) ≤ Nat.card (TupleOrbits G α n) := by
  classical
  let row : Fin p ⊕ ((Fin m × Fin a) ⊕ (Fin m × Fin b)) → α :=
    Sum.elim grid.params (Sum.elim (Function.uncurry grid.left) (Function.uncurry grid.right))
  let D := univ.image row
  let C := univ.image grid.cell
  have dcap : D.card ≤ p+m*(a+b) := (card_image_le (s := univ) (f := row)).trans (by simp [Nat.mul_add])
  have distinct : Function.Injective grid.cell := by
    intro u v eq
    have H := (grid.detects u.1 u.2 u).mpr rfl
    rw [eq] at H
    exact ((grid.detects u.1 u.2 v).mp H).symm
  have ccard : C.card = m^2 := by simp only [C,Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  refine ⟨D.card,dcap,?_⟩
  rw [← ccard]
  apply anchored_cell_orbit_count G D C (dcap.trans room)
  intro g hfix x hx y hy he
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  have anchor (z) : g.val (row z) = row z := hfix _ (mem_image_of_mem row (mem_univ z))
  let source := gridTuple grid.params (grid.left u.1) (grid.right u.2) (grid.cell u)
  let target := gridTuple grid.params (grid.left u.1) (grid.right u.2) (grid.cell v)
  have eqv : actionLanguageEquiv G g ∘ source = target := by
    funext j
    rcases j with i|(i|(i|i))
    · exact anchor (Sum.inl i)
    · exact anchor (Sum.inr (Sum.inl (u.1,i)))
    · exact anchor (Sum.inr (Sum.inr (u.2,i)))
    · exact he
  have H := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv G g) φ (v := source)
  rw [eqv] at H
  exact congrArg grid.cell ((grid.detects u.1 u.2 v).mp (H.mpr ((grid.detects u.1 u.2 u).mpr rfl))).symm

#print axioms anchored_cell_orbit_count
#print axioms formula_grid_tuple_bound
end KiwiLean.R418

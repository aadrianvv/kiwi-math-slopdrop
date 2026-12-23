# R418 #46 formula semantics, orbit match and growth checkpoints

CanonicalOrbitTypes, CutProfileBase, MutualCutBridge, HiddenParameterOrder and HiddenOrderGrowth have strict individual passes. Later coding grid, invariant-formula compactness and own-patch sources are unchecked drafts. This does not supply the missing BL/BBH theorem library or prove the full ranked entry.

## CanonicalOrbitTypes.lean

````lean
import KiwiLean.R418.ExteriorRamsey
import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Fintype.EquivFin

/-! The canonical relational language for a permutation action, including
the exact compatibility between full first-order types over a *finite*
set and the pointwise-stabilizer transport used by the patch argument.
No homogeneity, saturation, simplicity of the action or closure assumption
is needed here: a single atomic formula already recognizes each orbit. -/
namespace KiwiLean.R418

open FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u
variable {α : Type u} (G : Subgroup (_root_.Equiv.Perm α))

def actionTupleSetoid (τ : Type*) : Setoid (τ → α) where
  r := MatchOrbit G ∅
  iseqv := ⟨MatchOrbit.refl G ∅,fun h => h.symm,fun h k => h.trans k⟩

/-- All tuple orbits are named; repeated coordinates are allowed. Naming
these additional equality patterns is harmless, and handles parameters
overlapping the tuple without a case split. -/
def actionLanguage : FirstOrder.Language.{0,u} where
  Functions _ := Empty
  Relations n := Quotient (actionTupleSetoid G (Fin n))

def orbitName {n : ℕ} (a : Fin n → α) : (actionLanguage G).Relations n :=
  Quotient.mk (actionTupleSetoid G (Fin n)) a

instance canonicalActionStructure : (actionLanguage G).Structure α where
  funMap f := nomatch f
  RelMap r x := orbitName G x = r

/-- Each element of the given group defines a genuine first-order
automorphism; the converse is not required for finite matching. -/
def actionLanguageEquiv (g : G) : α ≃[actionLanguage G] α where
  toEquiv := g.val
  map_fun' := by intro n f; exact nomatch f
  map_rel' := by
    intro n r x
    change orbitName G (g.val ∘ x) = r ↔ orbitName G x = r
    have H : orbitName G x = orbitName G (g.val ∘ x) :=
      Quotient.sound (show MatchOrbit G ∅ x (g.val ∘ x) from ⟨g.val,g.property,by simp,fun _ => rfl⟩)
    rw [H]

variable {τ : Type*} [Fintype τ]

/-- Every orbit of finite indexed assignments is isolated by this *one*
positive atomic formula in the canonical language. -/
noncomputable def orbitAtom (v : τ → α) : (actionLanguage G).Formula τ :=
  (orbitName G (v ∘ (Fintype.equivFin τ).symm)).formula
    (fun i => Term.var ((Fintype.equivFin τ).symm i))

theorem realize_orbitAtom (v w : τ → α) :
    (orbitAtom G v).Realize w ↔ MatchOrbit G ∅ v w := by
  classical
  let e := Fintype.equivFin τ
  rw [orbitAtom,Formula.realize_rel]
  change orbitName G (w ∘ e.symm) = orbitName G (v ∘ e.symm) ↔ _
  constructor
  · intro h
    obtain ⟨g,hg,hD,hm⟩ := Quotient.exact h.symm
    refine ⟨g,hg,hD,fun i => ?_⟩
    simpa only [Function.comp_apply,e.symm_apply_apply] using hm (e i)
  · rintro ⟨g,hg,hD,hm⟩
    exact (Quotient.sound (show MatchOrbit G ∅ (v ∘ e.symm) (w ∘ e.symm) from
      ⟨g,hg,hD,fun i => hm (e.symm i)⟩)).symm

theorem same_formulas_iff_match (v w : τ → α) :
    (∀ φ : (actionLanguage G).Formula τ, φ.Realize v ↔ φ.Realize w) ↔ MatchOrbit G ∅ v w := by
  constructor
  · intro h
    exact (realize_orbitAtom G v w).mp ((h (orbitAtom G v)).mp
      ((realize_orbitAtom G v v).mpr (MatchOrbit.refl ..)))
  · rintro ⟨g,hg,_,hm⟩ φ
    have he : (actionLanguageEquiv G ⟨g,hg⟩) ∘ v = w := funext hm
    rw [← he]
    exact (StrongHomClass.realize_formula (actionLanguageEquiv G ⟨g,hg⟩) φ).symm

/-- Parameter constants are represented as extra free variables with their
values fixed. This is equivalent to equality of all formulas over D, not
just equality of parameter-free types. -/
def SameFormulasOver (D : Finset α) (v w : τ → α) : Prop :=
  ∀ φ : (actionLanguage G).Formula (τ ⊕ D),
    φ.Realize (Sum.elim v (fun d : D => d.val)) ↔
      φ.Realize (Sum.elim w (fun d : D => d.val))

theorem same_formulas_over_iff (D : Finset α) (v w : τ → α) :
    SameFormulasOver G D v w ↔ MatchOrbit G D v w := by
  classical
  unfold SameFormulasOver
  rw [same_formulas_iff_match]
  constructor
  · rintro ⟨g,hg,_,hm⟩
    exact ⟨g,hg,fun d hd => hm (Sum.inr ⟨d,hd⟩),fun i => hm (Sum.inl i)⟩
  · rintro ⟨g,hg,hD,hm⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (i|d)
    · exact hm i
    · exact hD d d.property

/-- The semantics of indiscernibility over parameters in the canonical
structure feeds the exact finite-orbit predicate already used by the
order tests, cut tests, thinning and exterior-palette arguments. -/
theorem orbit_indiscernible_iff_formulas {ι : Type*} [LinearOrder ι]
    (I : ι → α) (S : Set ι) (D : Finset α) :
    OrbitIndiscernibleOn G I S D ↔
      ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ S) → (∀ j, q j ∈ S) →
        SameFormulasOver G D (I ∘ p) (I ∘ q) := by
  constructor
  · intro h n p q hp hq
    exact (same_formulas_over_iff G D _ _).mpr (h n p q hp hq)
  · intro h n p q hp hq
    exact (same_formulas_over_iff G D _ _).mp (h n p q hp hq)

#print axioms same_formulas_over_iff
#print axioms orbit_indiscernible_iff_formulas
end KiwiLean.R418

````

## CutProfileBase.lean

````lean
import KiwiLean.R418.ExteriorRamsey

/-! The finite-order profiles of a singleton cut. Used independently by the
first-order mutual-indiscernibility bridge and the robust moving-marker test. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]

/-- The number of indices of an increasing list on the left of the cut. -/
noncomputable def leftCount (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) : ℕ := by
  classical exact ((indexBlock p).filter (· ∈ L)).card

/-- The orbit formulation of the BL cut conclusion: fixing a singleton,
increasing lists in `J` of the same left count can be matched. -/
def CutProfileInvariant (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) (J L : Set ι) : Prop :=
  ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ J) → (∀ j, q j ∈ J) → leftCount L p = leftCount L q →
    MatchOrbit G {y} (I ∘ p) (I ∘ q)

end KiwiLean.R418

````

## MutualCutBridge.lean

````lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.CutProfileBase
import Mathlib.Data.Finset.Sort

/-! A same-left-count orbit match is *derived* from literal first-order
mutual indiscernibility of the two sides over a singleton. First change
the left subtuple fixing the old right-side points, then change the right
subtuple fixing the new left-side points. No automorphism fixing the
whole opposite infinite side is required. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]
variable {G : Subgroup (Equiv.Perm α)}

noncomputable def leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) : Finset (Fin n) := by
  classical exact univ.filter fun j => p j ∈ L

@[simp] theorem mem_leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) (i : Fin n) :
    i ∈ leftSlots L p ↔ p i ∈ L := by classical simp [leftSlots]

theorem card_leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) :
    (leftSlots L p).card = leftCount L p := by
  classical
  simp only [leftCount,indexBlock,filter_map,card_map,leftSlots]
  rfl

/-- Initial subsets of a finite linear order are determined by their
cardinality. In particular equal left counts identify the actual slots,
not just a bijection between unnamed sets of slots. -/
theorem equal_leftSlots {L : Set ι} (hL : IsLowerSet L) {n : ℕ}
    (p q : Fin n ↪o ι) (h : leftCount L p = leftCount L q) :
    leftSlots L p = leftSlots L q := by
  classical
  have hc : (leftSlots L p).card = (leftSlots L q).card := by simpa only [card_leftSlots] using h
  by_cases hsub : leftSlots L p ⊆ leftSlots L q
  · exact eq_of_subset_of_card_le hsub hc.ge
  · obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp hsub
    have H : leftSlots L q ⊆ leftSlots L p := by
      intro b hb
      rcases le_total b a with hba | hab
      · exact (mem_leftSlots ..).mpr (hL (p.monotone hba) ((mem_leftSlots ..).mp ha))
      · exact False.elim (ha' ((mem_leftSlots ..).mpr (hL (q.monotone hab) ((mem_leftSlots ..).mp hb))))
    exact (eq_of_subset_of_card_le H hc.le).symm

/-- Literal formula-indiscernibility on S over the named point and all
entries of T; each formula has only finitely many parameters. -/
def FormulaSideIndiscernible (G : Subgroup (Equiv.Perm α)) (I : ι → α)
    (S T : Set ι) (y : α) : Prop :=
  ∀ D : Finset α, (∀ a ∈ D, a = y ∨ a ∈ I '' T) →
    ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ S) → (∀ j, q j ∈ S) →
      SameFormulasOver G D (I ∘ p) (I ∘ q)

private lemma partial_row_match {I : ι → α} {S : Set ι} {D : Finset α}
    (ind : OrbitIndiscernibleOn G I S D) {n : ℕ} (p q : Fin n ↪o ι) (U : Finset (Fin n))
    (hp : ∀ j ∈ U, p j ∈ S) (hq : ∀ j ∈ U, q j ∈ S) :
    ∃ g ∈ G, (∀ a ∈ D, g a = a) ∧ ∀ j ∈ U, g (I (p j)) = I (q j) := by
  classical
  let e := U.orderEmbOfFin rfl
  have hm := ind U.card (e.trans p) (e.trans q)
    (fun j => hp (e j) (U.orderEmbOfFin_mem rfl j)) (fun j => hq (e j) (U.orderEmbOfFin_mem rfl j))
  obtain ⟨g,hg,hD,hg'⟩ := hm
  refine ⟨g,hg,hD,?_⟩
  intro j hj
  have Hr : j ∈ Set.range e := by simpa [e,range_orderEmbOfFin] using hj
  obtain ⟨i,rfl⟩ := Hr
  exact hg' i

theorem cutProfile_of_mutual_formula_indiscernibility (I : ι → α) (y : α) (L R : Set ι)
    (lower : IsLowerSet L) (left : FormulaSideIndiscernible G I L R y)
    (right : FormulaSideIndiscernible G I R L y) :
    CutProfileInvariant G I y (L ∪ R) L := by
  classical
  intro n p q hp hq counts
  let A := leftSlots L p
  let B := univ \ A
  have HA := equal_leftSlots lower p q counts
  have haP (j : Fin n) : j ∈ A ↔ p j ∈ L := mem_leftSlots ..
  have haQ (j : Fin n) : j ∈ A ↔ q j ∈ L := by rw [show A=leftSlots L q from HA]; exact mem_leftSlots ..
  have hb (j : Fin n) : j ∈ B ↔ j ∉ A := by simp [B]
  have hbP (j : Fin n) (hj : j ∈ B) : p j ∈ R := (hp j).resolve_left (fun H => (hb j).mp hj ((haP j).mpr H))
  have hbQ (j : Fin n) (hj : j ∈ B) : q j ∈ R := (hq j).resolve_left (fun H => (hb j).mp hj ((haQ j).mpr H))
  let D := insert y (B.image (I ∘ p))
  have hD : ∀ a ∈ D, a=y ∨ a∈I '' R := by
    intro a ha
    rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨p j,hbP j hj,rfl⟩
  let E := insert y (A.image (I ∘ q))
  have hE : ∀ a ∈ E, a=y ∨ a∈I '' L := by
    intro a ha
    rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨q j,(haQ j).mp hj,rfl⟩
  obtain ⟨g,hg,hfix,hmove⟩ := partial_row_match
    ((orbit_indiscernible_iff_formulas G I L D).mpr (left D hD)) p q A
    (fun j => (haP j).mp) (fun j => (haQ j).mp)
  obtain ⟨f,hf,ffix,fmove⟩ := partial_row_match
    ((orbit_indiscernible_iff_formulas G I R E).mpr (right E hE)) p q B hbP hbQ
  refine ⟨f*g,G.mul_mem hf hg,?_,?_⟩
  · intro a ha
    have e : a=y := Finset.mem_singleton.mp ha
    subst a
    change f (g y)=y
    rw [hfix y (mem_insert_self ..),ffix y (mem_insert_self ..)]
  · intro j
    change f (g (I (p j)))=I (q j)
    by_cases hj : j ∈ A
    · rw [hmove j hj]
      exact ffix _ (mem_insert_of_mem (mem_image_of_mem (I ∘ q) hj))
    · have hB := (hb j).mpr hj
      have hgfix : g (I (p j)) = I (p j) := hfix _ (mem_insert_of_mem (mem_image_of_mem (I ∘ p) hB))
      rw [hgfix]
      exact fmove j hB

#print axioms cutProfile_of_mutual_formula_indiscernibility
end KiwiLean.R418

````

## HiddenParameterOrder.lean

````lean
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

````

## HiddenOrderGrowth.lean

````lean
import KiwiLean.R418.HiddenParameterOrder
import KiwiLean.R418.NormalizedOrbitBounds

/-! From the finite parameter-order tables to the infinite *lower*
labelled rate. The interpolation below proves dominance at every
sufficiently large n, not just at multiples of the parameter width. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal

private theorem factorial_dominates_scaled_power (c p m : ℕ) (large : 4*(p+1+c) ≤ m) :
    (c*m)^p < m.factorial := by
  let h := m/2
  have hm : h ≤ m := Nat.div_le_self _ _
  have cap : m ≤ 2*(h+1) := by dsimp [h]; omega
  have hc : 2*c ≤ h+1 := by dsimp [h]; omega
  have gap : 2*p < m-h := by dsimp [h]; omega
  have hh : 1 < h+1 := by dsimp [h]; omega
  have base : c*m ≤ (h+1)^2 := calc
    c*m ≤ c*(2*(h+1)) := Nat.mul_le_mul_left _ cap
    _ = (2*c)*(h+1) := by ring
    _ ≤ (h+1)*(h+1) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring
  calc (c*m)^p ≤ ((h+1)^2)^p := Nat.pow_le_pow_left base p
       _ = (h+1)^(2*p) := by rw [pow_mul]
       _ < (h+1)^(m-h) := Nat.pow_lt_pow_right hh gap
       _ ≤ h.factorial*(h+1)^(m-h) := Nat.le_mul_of_pos_left _ h.factorial_pos
       _ ≤ m.factorial := by
         simpa only [show h+(m-h)=m by omega] using (Nat.factorial_mul_pow_le_factorial (m := h) (n := m-h))

/-- On every large size, not only the aligned packet sizes, the orbit
count F exceeds n! times any preassigned exponential. -/
theorem factorial_escape_of_order_tables (F : ℕ → ℕ) {d : ℕ} (width : 0 < d)
    (mono : Monotone F) (bound : ∀ m : ℕ, m.factorial^m ≤ F (m*d) * (m*d)^(m*d)) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let C := (2*d)*(c+1)
  let p := 4*d
  let T := 4*(p+1+C)
  filter_upwards [eventually_ge_atTop ((T+1)*d)] with n hn
  let m := n/d
  let q := m*d
  have hT : T+1 ≤ m := (Nat.le_div_iff_mul_le width).2 hn
  have hm : 0 < m := by omega
  have hq : q ≤ n := Nat.div_mul_le_self n d
  have hpos : 0 < q := Nat.mul_pos hm width
  have hn' : 0 < n := hpos.trans_le hq
  have len : n ≤ 2*q := by
    have H : d*m+n%d=n := Nat.div_add_mod n d
    have He : q+n%d=n := by simpa only [q,Nat.mul_comm d m] using H
    have hdq : d ≤ q := Nat.le_mul_of_pos_left _ hm
    have hr := Nat.mod_lt n width
    omega
  have scaled : n*(c+1) ≤ C*m := calc
    n*(c+1) ≤ (2*q)*(c+1) := Nat.mul_le_mul_right _ len
    _ = C*m := by dsimp [C,q]; ring
  have nbase : n ≤ C*m := (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)).trans scaled
  have ncbase : n*c ≤ C*m := (Nat.mul_le_mul_left n (Nat.le_succ c)).trans scaled
  have powSize : 2*n ≤ p*m := (Nat.mul_le_mul_left 2 len).trans_eq (by dsimp [p,q]; ring)
  have posBase : 0 < C*m := hn'.trans_le nbase
  by_contra! small
  have hi := (mono hq).trans small
  have hqq : q^q ≤ n^n := (Nat.pow_le_pow_left hq q).trans (Nat.pow_le_pow_right hn' hq)
  have contradiction : m.factorial^m ≤ (C*m)^(p*m) := calc
    m.factorial^m ≤ F q*q^q := bound m
    _ ≤ (n.factorial*c^n)*n^n := Nat.mul_le_mul hi hqq
    _ ≤ (n*c)^n*n^n := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ n.factorial_le_pow)
    _ ≤ (C*m)^n*(C*m)^n := Nat.mul_le_mul (Nat.pow_le_pow_left ncbase n) (Nat.pow_le_pow_left nbase n)
    _ = (C*m)^(2*n) := by rw [two_mul,pow_add]
    _ ≤ (C*m)^(p*m) := Nat.pow_le_pow_right posBase powSize
  have H := Nat.pow_lt_pow_left (factorial_dominates_scaled_power C p m (show T ≤ m by omega)) hm.ne'
  rw [←pow_mul] at H
  exact contradiction.not_gt H

/-- A fixed first-order formula ordering arbitrarily long freely
reorderable finite sets forces the actual normalized labelled root
liminf to equal infinity in the original group action. b may even vary
with the finite configuration; no Stirling asymptotics are assumed. -/
theorem hidden_parameter_order_liminf_top {α : Type*} [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) {k : ℕ} (φ : (actionLanguage G).Formula (Fin k ⊕ Bool))
    (ordered : ∀ m : ℕ, ∃ (b : Fin k → α) (t : Fin m → α),
      (∀ i j, comparisonAt G φ b (t i) (t j) ↔ i < j) ∧
      ∀ σ : Equiv.Perm (Fin m), MatchOrbit G ∅ t (t ∘ σ)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  have raw (m : ℕ) : m.factorial^m ≤ F (m*(1+k)) * (m*(1+k))^(m*(1+k)) := by
    let : Finite (TupleOrbits G α (m*(1+k))) := oligo _
    obtain ⟨b,t,hs,hf⟩ := ordered m
    exact hidden_parameter_order_bound G b t φ hs hf
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_order_tables F (show 0<1+k by omega) (labelled_orbits_mono oligo) raw c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

#print axioms factorial_escape_of_order_tables
#print axioms hidden_parameter_order_liminf_top
end KiwiLean.R418

````

## TupleCodingGrid.lean

````lean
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
    · exact False.elim ((mem_sdiff.mp (w j).property).2 (e ▸ a.property))
    · exact False.elim ((mem_sdiff.mp (w i).property).2 (e.symm ▸ b.property))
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
  have dcap : D.card ≤ p+m*(a+b) := (card_image_le (s := univ) (f := row)).trans (by simp [Nat.mul_add,Nat.add_assoc])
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

````

## TupleCodingGrowth.lean

````lean
import KiwiLean.R418.TupleCodingGrid
import KiwiLean.R418.HiddenOrderGrowth

/-! A fixed-size tuple-coding configuration forces the lower labelled
rate to infinity. A table of side floor(n/D) for a fixed sufficiently
large D already suffices: after paying the anchors the squared cell
supply still defeats the one-factorial normalization. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal

theorem factorial_escape_of_grid_counts (F : ℕ → ℕ) (p l : ℕ)
    (tables : ∀ m n, p+m*l ≤ n → ∃ d ≤ p+m*l, (m^2-n)^(n-d) ≤ F n) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let D := 8*(p+l+1)
  let K := 6*D*(c+1)
  let T := 2*(K^2+2*D+1)
  filter_upwards [eventually_ge_atTop (T*D)] with n hn
  let m := n/D
  let w := m/2
  have hwid : 0 < D := by dsimp [D]; positivity
  have hT : T ≤ m := (Nat.le_div_iff_mul_le hwid).2 hn
  have hm : 0 < m := by dsimp [T] at hT; omega
  have hw : 0 < w := by dsimp [T] at hT; dsimp [w]; omega
  have hK : K^2 ≤ w := by dsimp [T] at hT; dsimp [w]; omega
  have hD : 2*D ≤ w := by dsimp [T] at hT; dsimp [w]; omega
  have hq : m*D ≤ n := Nat.div_mul_le_self n D
  have hn' : 0 < n := (Nat.mul_pos hm hwid).trans_le hq
  have ncap : n ≤ 2*(m*D) := by
    have H : D*m+n%D=n := Nat.div_add_mod n D
    rw [Nat.mul_comm D m] at H
    have hdq := Nat.le_mul_of_pos_left D hm
    have hr := Nat.mod_lt n hwid
    omega
  have mcap : m ≤ 3*w := by dsimp [w]; omega
  have upper : n ≤ 6*D*w := calc
    n ≤ 2*(m*D) := ncap
    _ ≤ 2*((3*w)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mcap)
    _ = _ := by ring
  have anchor : 4*(p+m*l) ≤ n := calc
    4*(p+m*l) ≤ 4*((p+l+1)*m) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.le_mul_of_pos_right p hm])
    _ ≤ m*D := by dsimp [D]; nlinarith only [Nat.zero_le ((p+l+1)*m)]
    _ ≤ n := hq
  obtain ⟨d,hanc,grid⟩ := tables m n (by omega)
  have high : n+w^2 ≤ m^2 := calc
    n+w^2 ≤ (6*D)*w+w^2 := Nat.add_le_add_right upper _
    _ ≤ (3*w)*w+w^2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = (2*w)^2 := by ring
    _ ≤ m^2 := Nat.pow_le_pow_left (by dsimp [w]; omega) _
  have core : w^2 ≤ m^2-n := by omega
  have pos : 0 < m^2-n := (Nat.pow_pos hw).trans_le core
  have base : (c+1)*n ≤ K*w := calc
    (c+1)*n ≤ (c+1)*(6*D*w) := Nat.mul_le_mul_left _ upper
    _ = K*w := by dsimp [K]; ring
  have four : ((c+1)*n)^4 ≤ (m^2-n)^3 := calc
    ((c+1)*n)^4 ≤ (K*w)^4 := Nat.pow_le_pow_left base _
    _ = (K^2)^2*w^4 := by ring
    _ ≤ w^2*w^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK _)
    _ = (w^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left core _
  have product : ((c+1)*n)^n ≤ (m^2-n)^(n-d) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc (((c+1)*n)^n)^4 = (((c+1)*n)^4)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n 4]
         _ ≤ ((m^2-n)^3)^n := Nat.pow_le_pow_left four _
         _ = (m^2-n)^(3*n) := (pow_mul ..).symm
         _ ≤ (m^2-n)^(4*(n-d)) := Nat.pow_le_pow_right pos (by omega)
         _ = ((m^2-n)^(n-d))^4 := by rw [pow_mul']
  calc n.factorial*c^n ≤ n^n*c^n := Nat.mul_le_mul_right _ n.factorial_le_pow
       _ = (n*c)^n := (mul_pow ..).symm
       _ < ((c+1)*n)^n := Nat.pow_lt_pow_left (by nlinarith only [hn']) hn'.ne'
       _ ≤ F n := product.trans grid

/-- The non-model-theoretic half of the reduction to monadic NIP:
actual finite instances of the tuple-coding formula contradict finite
lower labelled growth. The implication from failure of monadic NIP to
those finite instances is the distinct BL theorem, not assumed as an
axiom of this file. -/
theorem formula_grids_liminf_top {α : Type*} (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (GridVariables p a b))
    (grids : ∀ m, Nonempty (FormulaGrid G φ m)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  have counts (m n : ℕ) (room : p+m*(a+b) ≤ n) :
      ∃ d ≤ p+m*(a+b), (m^2-n)^(n-d) ≤ F n := by
    let : Finite (TupleOrbits G α n) := oligo _
    exact formula_grid_tuple_bound G (grids m).some room
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_grid_counts F p (a+b) counts c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

#print axioms factorial_escape_of_grid_counts
#print axioms formula_grids_liminf_top
end KiwiLean.R418

````

## FiniteInvariantFormulas.lean

````lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension

/-! Lift stabilizer-invariant comparisons from the quotient to real
parameters. Oligomorphy of injective tuples alone implies finiteness of
all assignment orbits over a fixed parameter tuple, including overlap.
Every invariant relation is a finite disjunction of actual orbit atoms. -/
namespace KiwiLean.R418
open Finset FirstOrder.Language
variable {α : Type*} (G : Subgroup (_root_.Equiv.Perm α))

theorem finite_assignment_orbits [Infinite α] (τ : Type*) [Fintype τ]
    (oligo : Finite (TupleOrbits G α (Fintype.card τ))) : Finite (Quotient (actionTupleSetoid G τ)) := by
  classical
  let q := Fintype.card τ
  let O := TupleOrbits G α q
  let : Finite O := oligo
  let key (s : O × (τ → Fin q)) : Quotient (actionTupleSetoid G τ) := Quotient.mk _ ((s.1.out : Fin q → α) ∘ s.2)
  apply Finite.of_surjective key
  intro x
  induction x using Quotient.inductionOn with
  | _ v =>
    let S := univ.image v
    obtain ⟨U,hinc,hs⟩ := Infinite.exists_superset_card_eq S q ((card_image_le (s := univ) (f := v)).trans (by simp [q]))
    let e := U.equivFinOfCardEq hs
    let u : Fin q ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    let addr (j : τ) : Fin q := e ⟨v j,hinc (mem_image_of_mem v (mem_univ j))⟩
    have atAddr (j : τ) : u (addr j)=v j := congrArg Subtype.val (e.symm_apply_apply _)
    let o : O := Quotient.mk _ u
    have H : Quotient.mk (MulAction.orbitRel G (Fin q ↪ α)) o.out = Quotient.mk _ u := o.out_eq
    obtain ⟨g,hg⟩ := Quotient.exact H
    refine ⟨(o,addr),Eq.symm (Quotient.sound (show MatchOrbit G ∅ v ((o.out : Fin q → α) ∘ addr) from ?_))⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    intro j
    rw [← atAddr j]
    exact DFunLike.congr_fun hg _

variable {τ β : Type*} [Fintype β]

noncomputable def parameterEntries (b : β → α) : Finset α := by classical exact univ.image b

def namedTupleSetoid (b : β → α) (τ : Type*) : Setoid (τ → α) where
  r := MatchOrbit G (parameterEntries b)
  iseqv := ⟨MatchOrbit.refl ..,fun h => h.symm,fun h k => h.trans k⟩

theorem match_after_naming (b : β → α) (v w : τ → α) :
    MatchOrbit G ∅ (Sum.elim b v) (Sum.elim b w) ↔ MatchOrbit G (parameterEntries b) v w := by
  classical
  constructor
  · rintro ⟨g,hg,_,hm⟩
    refine ⟨g,hg,?_,fun i => hm (Sum.inr i)⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show x∈univ.image b from hx)
    exact hm (Sum.inl j)
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|i)
    · exact fix _ (mem_image_of_mem b (mem_univ j))
    · exact move i

theorem finite_named_orbits [Infinite α] (b : β → α) (τ : Type*) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) : Finite (Quotient (namedTupleSetoid G b τ)) := by
  let : Finite (Quotient (actionTupleSetoid G (β ⊕ τ))) := finite_assignment_orbits G (β ⊕ τ) (oligo _)
  let join : Quotient (namedTupleSetoid G b τ) → Quotient (actionTupleSetoid G (β ⊕ τ)) :=
    Quotient.map (Sum.elim b) (fun v w h => (match_after_naming G b v w).mpr h)
  apply Finite.of_injective join
  intro x y he
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w => exact Quotient.sound ((match_after_naming G b v w).mp (Quotient.exact he))

/-- A single formula over *exactly the given parameter slots*, not a
possibly infinitary disjunction or parameters in an extension. -/
theorem formula_of_parameter_invariance [Infinite α] (b : β → α) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (R : (τ → α) → Prop)
    (inv : ∀ v w, MatchOrbit G (parameterEntries b) v w → (R v ↔ R w)) :
    ∃ φ : (actionLanguage G).Formula (β ⊕ τ), ∀ v, φ.Realize (Sum.elim b v) ↔ R v := by
  let O := Quotient (namedTupleSetoid G b τ)
  let : Finite O := finite_named_orbits G b τ oligo
  let P := {o : O // R o.out}
  let test (o : P) := orbitAtom G (Sum.elim b o.val.out)
  refine ⟨Formula.iSup test,?_⟩
  intro v
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨o,hs⟩
    have hm := (match_after_naming G b o.val.out v).mp ((realize_orbitAtom G _ _).mp hs)
    exact (inv _ _ hm).mp o.property
  · intro rv
    let o : O := Quotient.mk _ v
    have ok : MatchOrbit G (parameterEntries b) o.out v := Quotient.exact (show Quotient.mk (namedTupleSetoid G b τ) o.out = Quotient.mk _ v from o.out_eq)
    let p : P := ⟨o,(inv _ _ ok).mpr rv⟩
    exact ⟨p,(realize_orbitAtom G _ _).mpr ((match_after_naming G b _ _).mpr ok)⟩

#print axioms finite_named_orbits
#print axioms formula_of_parameter_invariance
end KiwiLean.R418

````

## OrbitCompactness.lean

````lean
import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.Order.KonigLemma

/-! Oligomorphic compactness *in the original permutation domain*, with
an explicitly named finite parameter tuple. Finitely realizable nested
conditions on finite tuples admit a single actual infinite realization.
No external model-existence, saturation, automorphisms of a monster, or
countability assumption on the original permutation domain is used. -/
namespace KiwiLean.R418
variable {α β : Type*} [Fintype β] {G : Subgroup (Equiv.Perm α)}

def takePrefix {i j : ℕ} (h : i ≤ j) (v : Fin j → α) (a : Fin i) : α := v (a.castLE h)

abbrev NamedStage (G : Subgroup (Equiv.Perm α)) (b : β → α) (n : ℕ) := Quotient (namedTupleSetoid G b (Fin n))

def projectNamed (b : β → α) {i j : ℕ} (h : i ≤ j) : NamedStage G b j → NamedStage G b i :=
  Quotient.map (takePrefix h) (by
    intro x y he
    obtain ⟨g,hg,hb,hm⟩ := he
    exact ⟨g,hg,hb,fun a => hm (a.castLE h)⟩)

private theorem projectNamed_refl (b : β → α) {i : ℕ} (x : NamedStage G b i) : projectNamed b (le_refl i) x=x := by
  induction x using Quotient.inductionOn with | _ v => rfl

private theorem projectNamed_trans (b : β → α) {i j k : ℕ} (ij : i≤j) (jk : j≤k) (x : NamedStage G b k) :
    projectNamed b ij (projectNamed b jk x)=projectNamed b (ij.trans jk) x := by
  induction x using Quotient.inductionOn with | _ v => rfl

/-- Prefix-local constraints may relate all slots and the fixed tuple b.
The finite existence hypothesis may be witnessed by a different tuple
for every n; neither actual infinite coherence nor globally compatible
representatives are supplied. -/
theorem oligomorphic_prefix_compactness [Infinite α] (G : Subgroup (Equiv.Perm α)) (b : β → α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (P : (n : ℕ) → (Fin n → α) → Prop)
    (invariant : ∀ n v w, MatchOrbit G (parameterEntries b) v w → (P n v ↔ P n w))
    (prefix : ∀ i j (h : i ≤ j) v, P j v → P i (takePrefix h v))
    (possible : ∀ n, ∃ v, P n v) : ∃ f : ℕ → α, ∀ n, P n (f ∘ Fin.val) := by
  classical
  let S (n : ℕ) := {o : NamedStage G b n // P n o.out}
  let foo (n : ℕ) : Finite (NamedStage G b n) := finite_named_orbits G b (Fin n) oligo
  let finiteS (n : ℕ) : Finite (S n) := by let : Finite (NamedStage G b n) := foo n; infer_instance
  let nonemptyS (n : ℕ) : Nonempty (S n) := by
    obtain ⟨v,hv⟩ := possible n
    let o : NamedStage G b n := Quotient.mk _ v
    exact ⟨⟨o,(invariant _ _ _ (Quotient.exact (show Quotient.mk (namedTupleSetoid G b (Fin n)) o.out=Quotient.mk _ v from o.out_eq))).mpr hv⟩⟩
  let : ∀ n, Nonempty (S n) := nonemptyS
  let : ∀ n, Finite (S n) := finiteS
  let π {i j : ℕ} (h : i≤j) (x : S j) : S i := by
    let o : NamedStage G b i := projectNamed b h x.val
    have H : Quotient.mk (namedTupleSetoid G b (Fin i)) (takePrefix h x.val.out)=o := congrArg (projectNamed b h) x.val.out_eq
    have eq : Quotient.mk (namedTupleSetoid G b (Fin i)) o.out=Quotient.mk _ (takePrefix h x.val.out) := o.out_eq.trans H.symm
    exact ⟨o,(invariant _ _ _ (Quotient.exact eq)).mpr (prefix i j h x.val.out x.property)⟩
  obtain ⟨f,consistent⟩ := exists_seq_forall_proj_of_forall_finite (α := S) (fun _ _ h x => π h x)
    (fun x => Subtype.ext (projectNamed_refl b x.val)) (fun ij jk x => Subtype.ext (projectNamed_trans b ij jk x.val)) (fun _ _ => Set.toFinite _)
  let W (n : ℕ) := {v : Fin n→α // Quotient.mk (namedTupleSetoid G b (Fin n)) v=(f n).val}
  have next (n : ℕ) (x : W n) : ∃ y : W (n+1), takePrefix (Nat.le_succ n) y.val=x.val := by
    let o := (f (n+1)).val
    let h := Nat.le_succ n
    have H := congrArg Subtype.val (consistent h)
    have restrict : Quotient.mk (namedTupleSetoid G b (Fin n)) (takePrefix h o.out)=Quotient.mk _ x.val :=
      (congrArg (projectNamed b h) o.out_eq).trans (H.trans x.property.symm)
    obtain ⟨g,hg,hb,hm⟩ := Quotient.exact restrict
    let y : Fin (n+1)→α := g ∘ o.out
    have ey : Quotient.mk (namedTupleSetoid G b (Fin (n+1))) y=o :=
      (Quotient.sound (show MatchOrbit G (parameterEntries b) o.out y from ⟨g,hg,hb,fun _ => rfl⟩)).symm.trans o.out_eq
    exact ⟨⟨y,ey⟩,funext hm⟩
  let w : (n : ℕ) → W n := Nat.rec ⟨(f 0).val.out,(f 0).val.out_eq⟩ (fun n x => (next n x).choose)
  have step (n : ℕ) : takePrefix (Nat.le_succ n) (w (n+1)).val=(w n).val := (next n (w n)).choose_spec
  have all (j i : ℕ) (h : i≤j) : takePrefix h (w j).val=(w i).val := by
    induction j generalizing i with
    | zero => obtain rfl : i=0 := by omega; rfl
    | succ j ih =>
      by_cases last : i=j+1
      · subst i; rfl
      · have ij : i≤j := by omega
        exact (congrArg (takePrefix ij) (step j)).trans (ih i ij)
  let seq (i : ℕ) := (w (i+1)).val ⟨i,Nat.lt_succ_self _⟩
  refine ⟨seq,?_⟩
  intro n
  have he : seq ∘ Fin.val = (w n).val := by
    funext j
    exact (congrFun (all n (j.val+1) j.isLt) ⟨j.val,Nat.lt_succ_self _⟩).symm
  rw [he]
  have H := ((f n).val.out_eq.trans (w n).property.symm)
  exact (invariant _ _ _ (Quotient.exact H)).mp (f n).property

#print axioms oligomorphic_prefix_compactness
end KiwiLean.R418

````

## OwnPersistentPatch.lean

````lean
import KiwiLean.R418.OrderWitness
import KiwiLean.R418.PersistentComponent
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Fin.Basic

/-! An actual non-totally-indiscernible sequence belongs to its own
persistent patch, including after deleting the named index. In the
quotient, a transversal indiscernible sequence therefore must be freely
reorderable. No BL singleton-cut theorem is needed for either fact. -/
namespace KiwiLean.R418
open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private def pinnedWord {w : ℕ} (a b : Fin w ↪o ι) (t : ι) (lo : ∀ j, a j<t) (hi : ∀ j, t<b j)
    (u : Fin w) : Fin w ↪o ι := by
  let f (z : Fin w) := if z<u then a z else if z=u then t else b z
  have strict : StrictMono f := by
    intro i j hij
    by_cases h : i<u
    · by_cases s : j<u
      · simpa only [f,ite_eq_left h,ite_eq_left s] using a.strictMono hij
      · by_cases s' : j=u
        · simpa only [f,ite_eq_left h,ite_eq_right s,ite_eq_left s'] using lo i
        · simpa only [f,ite_eq_left h,ite_eq_right s,ite_eq_right s'] using (lo i).trans (hi j)
    · have h' : ¬ j<u := by omega
      have j' : j≠u := by omega
      by_cases i' : i=u
      · simpa only [f,ite_eq_right h,ite_eq_left i',ite_eq_right h',ite_eq_right j'] using hi j
      · simpa only [f,ite_eq_right h,ite_eq_right i',ite_eq_right h',ite_eq_right j'] using b.strictMono hij
  exact strict.orderEmbedding f

private theorem swap_skip {n : ℕ} (u j : Fin n) :
    Equiv.swap u.castSucc u.succ (u.succ.succAbove j) = u.castSucc.succAbove j := by
  rcases lt_trichotomy j u with h|h|h
  · rw [Fin.succAbove_succ_of_le _ _ h.le,Fin.succAbove_castSucc_of_lt _ _ h]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · subst j; simp
  · rw [Fin.succAbove_succ_of_lt _ _ h,Fin.succAbove_castSucc_of_le _ _ h.le]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- The non-totality witness is taken on one finite subtuple of any
arity; no binary order relation is assumed. -/
def NotAnIndiscernibleSet (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∃ n (w : Fin n ↪o ι), ∃ σ : Equiv.Perm (Fin n), ¬MatchOrbit G ∅ (I∘w) ((I∘w)∘σ)

theorem sequence_in_own_persistent_patch [NoMinOrder ι] [NoMaxOrder ι] (I : ι → α)
    (ind : OrbitIndiscernibleOn G I Set.univ ∅) (nonTotal : NotAnIndiscernibleSet G I) (t : ι) :
    I t ∈ PersistentPatch G I := by
  classical
  obtain ⟨N,w,s,hs⟩ := nonTotal
  obtain ⟨n,u,test⟩ := robust_order_witness I Set.univ ∅ ind ⟨N,w,fun _ => Set.mem_univ _,s,hs⟩
  intro E good
  have hilo := (Set.Iio_infinite t).sdiff E.finite_toSet
  have hihi := (Set.Ioi_infinite t).sdiff E.finite_toSet
  obtain ⟨A,hA,hca⟩ := hilo.exists_subset_card_eq (n+1)
  obtain ⟨B,hB,hcb⟩ := hihi.exists_subset_card_eq (n+1)
  let a := A.orderEmbOfFin hca
  let b := B.orderEmbOfFin hcb
  have lo (j) : a j<t := (hA (A.orderEmbOfFin_mem hca j)).1
  have hi (j) : t<b j := (hB (B.orderEmbOfFin_mem hcb j)).1
  have hA' (j) : a j ∉ E := (hA (A.orderEmbOfFin_mem hca j)).2
  have hB' (j) : b j ∉ E := (hB (B.orderEmbOfFin_mem hcb j)).2
  let P := pinnedWord a b t lo hi
  have pval (v j : Fin (n+1)) : P v j = if j<v then a j else if j=v then t else b j := rfl
  have pin (v : Fin (n+1)) : P v v=t := by simp [pval]
  have afterDelete (v : Fin (n+1)) (j : Fin n) : P v (v.succAbove j) ∉ E := by
    rw [pval]
    by_cases h : v.succAbove j<v
    · simpa only [ite_eq_left h] using hA' (v.succAbove j)
    · simpa only [ite_eq_right h,ite_eq_right (v.succAbove_ne j)] using hB' (v.succAbove j)
  obtain ⟨g,hg,hfix,hmatch⟩ := good n (u.succ.succAboveOrderEmb.trans (P u.succ))
    (u.castSucc.succAboveOrderEmb.trans (P u.castSucc)) (afterDelete u.succ) (afterDelete u.castSucc)
  apply test (P u.succ) (P u.castSucc) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨g,hg,by simp,?_⟩
  intro j
  change g (I (P u.succ j)) = I (P u.castSucc (Equiv.swap u.castSucc u.succ j))
  by_cases same : j=u.succ
  · subst j; rw [pin,Equiv.swap_apply_right,pin]
    exact hfix _ (mem_singleton_self _)
  · obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq same
    rw [swap_skip]
    exact hmatch z

/-- The actual component partition, using all non-totally-indiscernible
sequences of the specified index order. Take ι=ℚ for the manuscript. -/
def genuineSequencePatches (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] : Set (Set α) :=
  SeqPatches G {I : ι ↪ α | OrbitIndiscernibleOn G I Set.univ ∅ ∧ NotAnIndiscernibleSet G I}

theorem freely_reorders_component_transversal [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (I : ι ↪ α) (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    (transversal : ∀ i j, i ≠ j → ¬Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) (I i) (I j))
    (n : ℕ) (w : Fin n ↪o ι) (σ : Equiv.Perm (Fin n)) : MatchOrbit G ∅ (I∘w) ((I∘w)∘σ) := by
  by_contra fail
  have nonTotal : NotAnIndiscernibleSet G I := ⟨n,w,σ,fail⟩
  have actual : PersistentPatch G (I:ι→α) ∈ genuineSequencePatches G ι := ⟨I,⟨ind,nonTotal⟩,rfl⟩
  let x := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨y,hy⟩ := exists_lt x
  apply transversal y x hy.ne
  exact Relation.ReflTransGen.single ⟨_,actual,sequence_in_own_persistent_patch I ind nonTotal y,
    sequence_in_own_persistent_patch I ind nonTotal x⟩

#print axioms sequence_in_own_persistent_patch
#print axioms freely_reorders_component_transversal
end KiwiLean.R418

````

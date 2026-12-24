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

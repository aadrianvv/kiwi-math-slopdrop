import KiwiLean.P25b.Issued

/-! R408 §§2–4 and the initial forward split of §6. All operation
and interval palettes and the priority bound are chosen before the
finite subset. Each original point occurs once, with its location
at the root given by an actual ambient automorphism. -/

noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize Forward FirstOrder FirstOrder.Language
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α}

def Initial (ops : Finset (Branch (Colours P))) (paths : Finset (Products P))
    (split : Restricted (paths : Set (Products P))) (t : Display P) :=
  Inputs.Uses ops t ∧
  ∀ (p : Forward.Path (Products P)) n, (machine P).Walk p t 0 n →
    (∀ j, j ≤ n → p.seg j j = 1) →
    (∀ s e, s ≤ e → e ≤ n → p.seg s e ∈ paths) ∧
    ∀ s e, e ≤ n → Absorbs p (split.level p) s e

theorem initial_trees [Infinite α] [Countable α] (P : Base α) (laws : RowLaws P.G)
    (k : ℕ) (charts : ∀ F V : Finset α, F.card ≤ k → Nonempty (Chart P F V))
    (data : ∀ V, Atomic P.G k ∅ V) :
    ∃ (ops : Finset (Branch (Colours P))) (paths : Finset (Products P))
      (split : Restricted (paths : Set (Products P))),
      ∀ V : Finset α, ∃ (t : Display P) (A : State P) (g : Equiv.Perm α),
        g ∈ P.G ∧ Faithful t A V g ∧ Initial ops paths split t := by
  obtain ⟨D,norm⟩ := bounded_products P laws
  obtain ⟨T,ops⟩ := bounded_operations P
  obtain ⟨B,Q,R,build⟩ := uniform (L := Point P) (machine P) D T
  refine ⟨B,Q,R,?_⟩
  intro V
  obtain ⟨c⟩ := charts ∅ V (by simp)
  obtain ⟨t,h⟩ := issue charts (data V) c
  obtain ⟨s,r,used,paths⟩ := build t (h.admissible laws norm ops) 1
  exact ⟨s,c.state,(c.adjust 1).g,(c.adjust 1).mem,h.correct r,used,paths⟩

theorem monadic_initial [Countable α] [Infinite α] {L : Language}
    [L.Structure α] [Countable L.Symbols]
    (o : ∀ n : ℕ, Finite (TupleOrbits (automorphisms L α) α n))
    (h : MonadicallyNIP L α) :
    ∃ (P : Base α), P.G = automorphisms L α ∧ TupleLaws P.G ∧
      ∃ (ops : Finset (Branch (Colours P))) (paths : Finset (Products P))
        (split : Restricted (paths : Set (Products P))),
      ∀ V : Finset α, ∃ (t : Display P) (A : State P) (g : Equiv.Perm α),
        g ∈ P.G ∧ Faithful t A V g ∧ Initial ops paths split t := by
  obtain ⟨laws,k,data⟩ := guarded_decomposition o h
  obtain ⟨U,place⟩ := (oligo_univ o).normalize (k+k)
  let P : Base α := ⟨_,U,automorphisms_closed L α,oligo_univ o⟩
  refine ⟨P,rfl,laws,initial_trees P laws.rows (k+k) ?_ (fun V => (data V).atomic P.cl)⟩
  intro F V small
  obtain ⟨g,hg,m⟩ := place F small
  exact Chart.exists_chart g hg m V

#print axioms monadic_initial
end KiwiLean.P25b

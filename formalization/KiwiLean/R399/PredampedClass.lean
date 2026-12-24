import KiwiLean.R399.Simultaneous
import KiwiLean.R399.HigherGrowth
import KiwiLean.R399.MergeSequence

/-!
# R399 §§2–6: uniform predamping for a translinear graph class

Use the original graph and the fixed-depth transductions separately.
Their constants, and hence the selected damping thresholds, precede the
choice of input graph. For a small base set A the old partition already
has bounded size; no stability condition is needed at that transition.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

universe u

variable {V D : Type*}

theorem image_card_le_labels [Fintype V] [DecidableEq D] (P : V → D) (X : Finset V) :
    (X.image P).card ≤ (labels P).card := by
  refine card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h)
  intro b hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  exact mem_labels.mpr ⟨x,rfl⟩

theorem openType_start (row : V → V → Prop) [Fintype V] :
    Function.Injective (openType row univ) := by
  intro x y he
  simpa [openType] using he

theorem openType_end (row : V → V → Prop) (x y : V) :
    openType row ∅ x = openType row ∅ y := by
  simp [openType,trace]

theorem openType_small [Fintype V] (row : V → V → Prop)
    {A : Finset V} {q a : ℕ} (ht : TraceBound row a) (ha : A.card < 4*q) :
    (labels (openType row A)).card ≤ 1 + (a+1)*(4*q) := by
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    have hs : (labels (openType row ∅)).card ≤ 1 := by
      apply card_le_one.mpr
      intro c hc d hd
      obtain ⟨x,rfl⟩ := mem_labels.mp hc
      obtain ⟨y,rfl⟩ := mem_labels.mp hd
      exact openType_end _ _ _
    omega
  · exact (openType_upper row ht _ h).trans ((Nat.mul_le_mul_left _ ha.le).trans
      (Nat.le_add_left _ _))

/-- The bridge to the class statement. Every transition either has few
old parts or admits the open-row approximation on all its new parts. -/
theorem Translinear.damped_sequences {𝒞 : GraphClass.{u}} (h : Translinear 𝒞) (r : ℕ) :
    ∃ p k H : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 𝒞 G →
      ∃ (m : ℕ) (B : ℕ → Finset V), B 0 = univ ∧ B m = ∅ ∧
        ∀ i < m, B (i+1) ⊆ B i ∧
          ((labels (openType G.Adj (B i))).card ≤ p ∨
            Damped G.Adj (higherType G.Adj (B i) r) (B (i+1)) k H) := by
  obtain ⟨a,ha,ht⟩ := h.trace_bound
  obtain ⟨b,hb,hr⟩ := h.higher_type_bound r
  obtain ⟨q,k,_,_,hseq⟩ := simultaneous.{u,u} ha hb
  refine ⟨1 + (a+1)*(4*q),k,32*b,?_⟩
  intro V _ G hG
  have hs (x y : V) : G.Adj x y = G.Adj y x :=
    propext ⟨SimpleGraph.Adj.symm,SimpleGraph.Adj.symm⟩
  obtain ⟨m,B,h₀,hm,hstep⟩ := hseq G.Adj (fun A => higherType G.Adj A r)
    hs (ht G hG) (hr G hG)
  refine ⟨m,B,h₀,hm,?_⟩
  intro i hi
  refine ⟨(hstep i hi).1,?_⟩
  rcases lt_or_ge (B i).card (4*q) with hsmall|hlarge
  · exact Or.inl (openType_small _ (ht G hG) hsmall)
  · exact Or.inr ((hstep i hi).2 hlarge)

/-- Bounded merge-width means one bound per radius, uniform over input
graphs. The finite sequence of partitions is encoded by equality of
labels; its length, label type and resolved pairs may depend on the input. -/
def BoundedMergeWidth (𝒞 : GraphClass.{u}) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 𝒞 G →
    ∃ (m : ℕ) (D : Type u) (Q : ℕ → V → D) (R : ℕ → V → Finset V),
      MergeSequence G.Adj Q R m r k

end KiwiLean.R399

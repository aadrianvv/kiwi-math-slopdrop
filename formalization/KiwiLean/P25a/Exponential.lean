import KiwiLean.P25a.GuardTrees

/-! R407 §8. A uniform supply of bounded cuts implies exponential growth
of the orbits of unordered sets. No bound on the arities of orbit tests
or on the size of the full profinite quotient occurs in this assertion. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
open scoped Pointwise
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {G : GroupOn α} {k b m : ℕ}

def AtMostExponential (G : GroupOn α) :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card (SetOrbits G α n) ≤ C^n

theorem Splits.exponential [Infinite α] [Countable α] (s : Splits G k)
    (cl : Closed G) (o : Oligo G Set.univ) : AtMostExponential G := by
  obtain ⟨p⟩ := o.palette cl k
  let : Finite p.Cut := p.cut_finite o
  let c := Nat.card (Option (p.Leaf ⊕ p.Instruction))
  refine ⟨c^(4*k+4),?_⟩
  intro n hn
  choose t desc bound using fun q : SetOrbits G α n =>
    p.describe cl s ∅ q.out.val (by simp)
  have inj : Function.Injective t := by
    intro x y he
    have d := desc x
    rw [he] at d
    obtain ⟨g,hg,e⟩ := p.unique cl (desc y) d
    have hG := residual_le (show Closed (guard G ∅) from cl.fix _) hg
    let f : G := ⟨g,hG.1⟩
    have eq : f • y.out = x.out := by
      apply Subtype.ext
      exact e
    have same : Quotient.mk (MulAction.orbitRel G (Set.powersetCard α n)) x.out =
        Quotient.mk _ y.out := Quotient.sound ⟨f,eq⟩
    exact x.out_eq.symm.trans (same.trans y.out_eq)
  have small (q : SetOrbits G α n) : (t q).word.length ≤ (4*k+4)*n := by
    have z := bound q
    rw [q.out.property,card_empty] at z
    exact z.trans (budget_linear (Nat.zero_le _) hn)
  rw [← pow_mul]
  exact Tree.cardinality t inj small

noncomputable def side (V : Finset α) (X : Set α) : Finset α := by
  classical
  exact {a ∈ V | a ∈ X}

omit [DecidableEq α] in
@[simp] theorem mem_side {a : α} {V : Finset α} {X : Set α} :
    a ∈ side V X ↔ a ∈ V ∧ a ∈ X := by
  classical
  exact mem_filter

theorem side_union (V : Finset α) (X : Set α) : V = side V X ∪ side V Xᶜ := by
  classical
  ext a
  simp only [mem_union,mem_side,Set.mem_compl_iff]
  tauto

omit [DecidableEq α] in
theorem side_sub (V : Finset α) (X : Set α) : (↑(side V X) : Set α) ⊆ X :=
  fun _ ha => (mem_side.mp ha).2

omit [DecidableEq α] in
theorem side_le (V : Finset α) (X : Set α) : (side V X).card ≤ V.card :=
  card_le_card (fun _ ha => (mem_side.mp ha).1)

def CanCut (G : GroupOn α) (m : ℕ) (W : Finset α) : Prop :=
  ∃ (X : Set α) (A B : Finset α), Stable (guard G A) X ∧ A.card ≤ m ∧ B.card ≤ m ∧
    (side W X).Nonempty ∧ (side W Xᶜ).Nonempty ∧
    (side W X ∪ A).card < W.card ∧ (side W Xᶜ ∪ B).card < W.card ∧
    ∀ F : Finset α, Independent G F (side F X ∪ A) X ∧ Independent G F (side F Xᶜ ∪ B) Xᶜ

theorem splits_of_cuts (h : ∀ W : Finset α, b ≤ W.card → CanCut G m W) :
    Splits G (b+m) := by
  intro F V hf hv
  let W := if b ≤ F.card then F else V
  have hw : b ≤ W.card := by unfold W; split <;> omega
  obtain ⟨X,A,B,named,a,d,u,w,l,r,join⟩ := h W hw
  refine ⟨_,_,X,side V X,side V Xᶜ,side_union ..,side_sub ..,side_sub ..,
    ?_,?_,?_,?_,?_,join F⟩
  · by_cases big : b ≤ F.card
    · have eq : W = F := by simp [W,big]
      rw [eq] at l
      exact l.le.trans hf
    exact (card_union_le ..).trans (Nat.add_le_add ((side_le F X).trans (by omega)) a)
  · by_cases big : b ≤ F.card
    · have eq : W = F := by simp [W,big]
      rw [eq] at r
      exact r.le.trans hf
    exact (card_union_le ..).trans (Nat.add_le_add ((side_le F Xᶜ).trans (by omega)) d)
  · intro empty
    by_cases big : b ≤ F.card
    · simpa [W,big] using l
    have eq : W = V := by simp [W,big]
    rw [eq] at w
    exact ((card_pos.mpr w).ne' empty).elim
  · intro empty
    by_cases big : b ≤ F.card
    · simpa [W,big] using r
    have eq : W = V := by simp [W,big]
    rw [eq] at u
    exact ((card_pos.mpr u).ne' empty).elim
  · exact named.sub (fun _ hg => ⟨hg.1,fun t ht => hg.2 t (mem_union_right _ ht)⟩)

theorem exponential_of_cuts [Infinite α] [Countable α] (cl : Closed G)
    (o : ∀ n, Finite (TupleOrbits G α n))
    (h : ∀ W : Finset α, b ≤ W.card → CanCut G m W) : AtMostExponential G :=
  (splits_of_cuts h).exponential cl (oligo_univ o)

#print axioms exponential_of_cuts
end KiwiLean.P25a

import KiwiLean.R399.NestedTransversals

/-!
# R399: persistent resolved pairs and merge-width

Following Drabik et al., Theorem 5.1, take the cumulative union of the
residual edges of the transversal flips. Coarsening ensures that any
later flip was already an allowed flip when an edge was introduced.
Thus each such edge still has bounded-length replacement in every
current flip. We measure width against the *preceding* partition.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C D : Type*}

/-- A finite merge sequence indexed from 0 to m inclusive. Its resolved
pairs are represented by symmetric, loop-free neighborhoods. Among
unresolved distinct pairs, adjacency depends only on the two labels. -/
structure MergeSequence (row : V → V → Prop) (Q : ℕ → V → D)
    (R : ℕ → V → Finset V) (m r k : ℕ) : Prop where
  start : Function.Injective (Q 0)
  finish : ∀ u v, Q m u = Q m v
  coarsen : ∀ i < m, ∀ ⦃u v⦄, Q i u = Q i v → Q (i+1) u = Q (i+1) v
  increasing : ∀ i < m, ∀ u, R i u ⊆ R (i+1) u
  loopless : ∀ i ≤ m, ∀ u, u ∉ R i u
  symmetric : ∀ i ≤ m, ∀ u v, v ∈ R i u → u ∈ R i v
  homogeneous : ∀ i ≤ m, ∀ u v x y, Q i u = Q i x → Q i v = Q i y →
    u ≠ v → x ≠ y → v ∉ R i u → y ∉ R i x → row u v = row x y
  width : ∀ i < m, ∀ x, ((closedReach (R (i+1)) x r).image (Q i)).card ≤ k

namespace Resolution

variable [Fintype V] (row : V → V → Prop) (P : ℕ → V → C)
    (f : ℕ → V → V → Prop)

/-- At time i include all residual pairs introduced at any step j ≤ i. -/
def cumulative (i : ℕ) (u : V) : Finset V :=
  univ.filter fun v => ∃ j ≤ i, v ∈ flipNeighbors row (f j) u

theorem mem_cumulative {i : ℕ} {u v : V} :
    v ∈ cumulative row f i u ↔ ∃ j ≤ i, v ∈ flipNeighbors row (f j) u := by
  simp [cumulative]

theorem increasing {i l : ℕ} (h : i ≤ l) (u : V) :
    cumulative row f i u ⊆ cumulative row f l u := by
  intro v hv
  obtain ⟨j,hj,hv⟩ := (mem_cumulative row f).mp hv
  exact (mem_cumulative row f).mpr ⟨j,hj.trans h,hv⟩

theorem loopless (i : ℕ) (u : V) : u ∉ cumulative row f i u := by
  intro h
  obtain ⟨_,_,hd⟩ := (mem_cumulative row f).mp h
  exact (mem_flipNeighbors.mp hd).1 rfl

theorem symmetric (hsym : ∀ ⦃u v⦄, row u v → row v u)
    (hf : ∀ i x y, f i x y = f i y x) (i : ℕ) (u v : V)
    (h : v ∈ cumulative row f i u) : u ∈ cumulative row f i v := by
  obtain ⟨j,hj,he⟩ := (mem_cumulative row f).mp h
  obtain ⟨hne,hd⟩ := mem_flipNeighbors.mp he
  refine (mem_cumulative row f).mpr ⟨j,hj,mem_flipNeighbors.mpr ⟨hne.symm,?_⟩⟩
  rw [hf j v u,propext (show row v u ↔ row u v from ⟨fun h => hsym h,fun h => hsym h⟩)]
  exact hd

theorem homogeneous {Q : ℕ → V → D} (hf : ∀ i, BlockFlip (Q i) (f i))
    (i : ℕ) (u v x y : V) (hux : Q i u = Q i x) (hvy : Q i v = Q i y)
    (huv : u ≠ v) (hxy : x ≠ y) (ha : v ∉ cumulative row f i u)
    (hb : y ∉ cumulative row f i x) : row u v = row x y := by
  have he (a b : V) (hne : a ≠ b) (h : b ∉ cumulative row f i a) :
      row a b = f i a b := by
    by_contra hd
    exact h ((mem_cumulative row f).mpr ⟨i,le_rfl,mem_flipNeighbors.mpr ⟨hne,hd⟩⟩)
  rw [he u v huv ha,he x y hxy hb]
  exact (hf i).2 u v x y hux hvy

omit [Fintype V] in
theorem coarsens {m : ℕ}
    (hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ m) {u v : V} (h : P j u = P j v) :
    P i u = P i v := by
  induction i, hji using Nat.le_induction with
  | base => exact h
  | succ i _ ih => exact hc i hi (ih (Nat.le_of_succ_le hi))

/-- If every new edge is t-close in every flip at insertion, all the
accumulated edges are still t-close in every flip at the current stage. -/
theorem firm {m t : ℕ}
    (hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y)
    (hfirm : ∀ i u v, row u v ≠ f i u v → ∀ g, BlockFlip (P i) g →
      v ∈ closedReach (flipNeighbors row g) u t)
    {i : ℕ} (hi : i ≤ m) (g : V → V → Prop) (hg : BlockFlip (P i) g)
    (u v : V) (h : v ∈ cumulative row f i u) :
    v ∈ closedReach (flipNeighbors row g) u t := by
  obtain ⟨j,hj,he⟩ := (mem_cumulative row f).mp h
  refine hfirm j u v (mem_flipNeighbors.mp he).2 g ⟨hg.1,?_⟩
  intro x y x' y' hx hy
  exact hg.2 x y x' y' (coarsens P hc hj hi hx) (coarsens P hc hj hi hy)

end Resolution

open Resolution

variable [Fintype V]

/-- Merge-sequence construction with the local refined-ball estimate
isolated. The estimate can use either a chosen flip or the intersection
of all the current flip balls. -/
theorem merge_of_local_bound (row : V → V → Prop) (P : ℕ → V → C)
    (m : ℕ) (hi : Function.Injective (P 0)) (hf : ∀ x y, P m x = P m y)
    (hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y)
    (hsym : ∀ ⦃u v⦄, row u v → row v u) (r K : ℕ)
    (hlocal : ∀ i < m, ∀ S : Finset V, Set.InjOn (P i) ↑S → ∀ x (U : Finset V),
      (∀ g, BlockFlip (P (i+1)) g → U ⊆ closedReach (flipNeighbors row g) x (6*r)) →
        (U.image (refined row (P i) S)).card ≤ K) :
    ∃ (Q : ℕ → V → C × Finset V) (R : ℕ → V → Finset V),
      MergeSequence row Q R m r K := by
  obtain ⟨S,hS,_,h₀,h₁,h₂⟩ := exists_nested_transversals row P m hi hf hc
  let Q := fun i => refined row (P i) (S i)
  choose f hg hfirm using fun i =>
    Transversal.exists_short_flip row (P i) (S i) (hS i).1 hsym
  refine ⟨Q,cumulative row f,h₀,h₁,h₂,fun i _ => increasing row f (Nat.le_succ i),
    fun i _ => loopless row f i,fun i _ => symmetric row f hsym (fun j => (hg j).1) i,
    fun i _ => homogeneous row f hg i,?_⟩
  intro i him x
  have hde : (fun a b : C × Finset V => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (C × Finset V)) := Subsingleton.elim _ _
  rw [hde]
  apply hlocal i him (S i) (hS i).2 x
  intro g hflip
  have he := firm row P f hc hfirm (i := i+1) him g hflip
  have hmono : Monotone (closedReach (flipNeighbors row g) x) :=
    monotone_nat_of_le_succ (closedReach_step _ _)
  exact (closedReach_of_local_replacement _ _ 3 he x r).trans
    (hmono (Nat.mul_le_mul_right r (by decide : 3 ≤ 6)))

/-- A chosen bounded-width flip suffices. Here only the local counting
estimate hcount is supplied; the transversals, cumulative resolved sets,
and all merge-sequence conditions are derived. -/
theorem exists_merge_sequence (row : V → V → Prop) (P : ℕ → V → C)
    (m : ℕ) (hi : Function.Injective (P 0)) (hf : ∀ x y, P m x = P m y)
    (hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y)
    (hsym : ∀ ⦃u v⦄, row u v → row v u) (r k : ℕ)
    (hw : ∀ i < m, ∃ g, BlockFlip (P (i+1)) g ∧
      ∀ x, ((closedReach (flipNeighbors row g) x (6*r+1)).image (P i)).card ≤ k)
    (hcount : ∀ (A B : V → C) (S : Finset V),
      (∀ ⦃x y⦄, A x = A y → B x = B y) → Set.InjOn A ↑S → ∀ g, BlockFlip B g →
      ∀ x, ((closedReach (flipNeighbors row g) x (6*r+1)).image A).card ≤ k →
        ((closedReach (flipNeighbors row g) x (6*r)).image (refined row A S)).card ≤ k*2^k) :
    ∃ (Q : ℕ → V → C × Finset V) (R : ℕ → V → Finset V),
      MergeSequence row Q R m r (k*2^k) := by
  apply merge_of_local_bound row P m hi hf hc hsym
  intro i him S hinj x U hU
  obtain ⟨g,hg,hwidth⟩ := hw i him
  exact (card_le_card (image_subset_image (hU g hg))).trans
    (hcount (P i) (P (i+1)) S (hc i him) hinj g hg x (hwidth x))

end KiwiLean.R399

module

public import KiwiLean.P5a.SparseLayer
public import KiwiLean.P5a.SparseSelection
public import KiwiLean.P5a.MovingAdjacent

/-! # A predictable comparison policy with two sparse record streams

One stream selects the parent corrections and a second stream selects
their children. Subtract the former layer from the latter. The reference
block of both layers is the parent, including when a child is active.
The exact replay identity holds for every possible fresh step. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory ClockGrid SparseGrid

variable {Ω ι κ : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {m d n : ℕ} {r : ℤ} {c : ℝ} {z : ℕ → ℤ}

namespace MovingPolicy

def minus (p : MovingPolicy Ω ι) (q : MovingPolicy Ω κ) : MovingPolicy Ω (ι ⊕ κ) where
  terms t := (p.terms t).disjSum (q.terms t)
  A := Sum.elim p.A q.A
  B := Sum.elim p.B q.B
  W := Sum.elim p.W (fun k t ω => -q.W k t ω)

theorem predictable_minus {p : MovingPolicy Ω ι} {q : MovingPolicy Ω κ}
    {ℱ : Filtration ℕ M} (hp : p.Predictable ℱ n) (hq : q.Predictable ℱ n) :
    (p.minus q).Predictable ℱ n := by
  constructor
  · intro t ht k hk
    cases k with
    | inl i => exact hp.left t ht i (inl_mem_disjSum.mp hk)
    | inr i => exact hq.left t ht i (inr_mem_disjSum.mp hk)
  · intro t ht k hk
    cases k with
    | inl i => exact hp.right t ht i (inl_mem_disjSum.mp hk)
    | inr i => exact hq.right t ht i (inr_mem_disjSum.mp hk)
  · intro t ht k hk
    cases k with
    | inl i => exact hp.coeff t ht i (inl_mem_disjSum.mp hk)
    | inr i => exact (hq.coeff t ht i (inr_mem_disjSum.mp hk)).neg

omit M in
theorem width_minus (p : MovingPolicy Ω ι) (q : MovingPolicy Ω κ) (t : ℕ) (ω : Ω) :
    (p.minus q).width t ω = p.width t ω + q.width t ω := by
  simp only [width, minus, sum_disjSum, Sum.elim_inl, Sum.elim_inr, abs_neg]

theorem eval_minus (p : MovingPolicy Ω ι) (q : MovingPolicy Ω κ) (t : ℕ) (ω : Ω) (y : ℝ) :
    (p.minus q).eval μ X t ω y = p.eval μ X t ω y - q.eval μ X t ω y := by
  simp only [eval, minus, sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul,
    sum_neg_distrib, sub_eq_add_neg]

end MovingPolicy

namespace SparseReplay

abbrev Streams := Records × Records

noncomputable def streams (μ : Measure Ω) (X : ℕ → Ω → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n : ℕ) (ω : Ω) : Streams :=
  (encode μ X S r d c z n ω, encode μ X (children S) r d c z n ω)

noncomputable def comparePolicy (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) (c : ℝ) (l : Streams)
    (a : ClockNode m → ℝ) : MovingPolicy Ω (Term (m+1) ⊕ Term m) :=
  (layer μ X (children S) r d c l.2 (fun q => block r d (clockParent q))
    (fun q => a (clockParent q))).minus (layer μ X S r d c l.1 (block r d) a)

theorem compare_predictable (h : ClockLaw X μ) (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ)
    (c : ℝ) (l : Streams) (a : ClockNode m → ℝ) (n : ℕ) :
    (comparePolicy μ X S r d c l a).Predictable (walkPast h.meas) n :=
  MovingPolicy.predictable_minus (layer_predictable h _ _ _ _ _ _ _ _)
    (layer_predictable h _ _ _ _ _ _ _ _)

theorem compare_width (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hm : m+1 < d) (S : Finset (ClockNode (m+1))) (r : ℤ) (l : Streams)
    (a : ClockNode (m+1) → ℝ) (ha : ∀ p ∈ S, |a p| ≤ 2) (t : ℕ) (ω : Ω) :
    (comparePolicy μ X S r d c l a).width t ω ≤ 4 * (width d (m+1) : ℝ) := by
  have hp := layer_width (w := width d (m+1)) h hc hC S r d l.1 (block r d)
    (fun _ _ => Subset.rfl) (fun p _ => ⟨left r d p, Subset.rfl⟩) a ha t ω
  have hq := layer_width (w := width d (m+1)) h hc hC (children S) r d l.2
    (fun q => block r d (clockParent q)) (fun q _ => parent_subset hm q)
    (fun q _ => ⟨left r d (clockParent q), Subset.rfl⟩)
    (fun q => a (clockParent q)) (fun q hq => ha _ (mem_children.mp hq)) t ω
  rw [comparePolicy, MovingPolicy.width_minus]
  exact (add_le_add hq hp).trans_eq (by ring)

private theorem sum_children (S : Finset (ClockNode m)) (f : ClockNode (m+1) → ℝ) :
    ∑ q ∈ children S, f q = ∑ p ∈ S, (f (clockChild p false) + f (clockChild p true)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  have he : children S = (univ ×ˢ S).map e.toEmbedding := by
    ext q
    obtain ⟨⟨b,p⟩, rfl⟩ := e.surjective q
    rw [mem_children,mem_map_equiv]
    change clockParent (clockChild p b) ∈ S ↔ _
    simp
  rw [he, sum_map, sum_product_right]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  exact add_comm (f (clockChild p true)) (f (clockChild p false))

theorem compare_eval (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hm : m+1 < d) (hz : IsSchedule r (2^d) z) (S : Finset (ClockNode (m+1)))
    (a : ClockNode (m+1) → ℝ) (n t : ℕ) (ω : Ω) (y : ℝ) :
    let l := streams μ X S r d c z n ω
    let R := walk (sample X ω)
    (comparePolicy μ X S r d c l a).eval μ X t ω y =
      ∑ p ∈ S, a p * comparisonIncrement μ (X 0) R z n r d c p t y := by
  intro l R
  have hp := layer_eval h hc hC hm.le hz S (block r d) (fun _ _ => block_nonempty _ _ _)
    a n t ω y
  have hq := layer_eval h hc hC hm hz (children S) (fun q => block r d (clockParent q))
    (fun _ _ => block_nonempty _ _ _) (fun q => a (clockParent q)) n t ω y
  rw [comparePolicy, MovingPolicy.eval_minus]
  refine (congrArg₂ (· - ·) hq hp).trans ?_
  rw [sum_children, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [clockParent_child, comparisonIncrement, mul_sub, mul_add, R]

end SparseReplay
end KiwiLean.P5a

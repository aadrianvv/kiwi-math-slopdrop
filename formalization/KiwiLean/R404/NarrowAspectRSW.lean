import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

/-! # A single aspect increment suffices for the two finite Nolin RSW inputs

Here `C p w n` denotes a width-w, height-n crossing probability. The ordering
of the quantifiers in `positive` and `at_one` is that of the two fields of
`RectangleBlock.FiniteBernoulliRSW`. Only the estimate for width
`n + ⌈n/15⌉` has to be supplied. The connector is a square in the overlap.
For uncoloured end sides, removing both end rows and columns subtracts
two from every dimension and preserves the horizontal displacement w-n.

The proof is independent of the product-space construction. The event
version of the gluing estimate below keeps the two Harris applications
explicit. In particular no independence of overlapping rectangles is used.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect

variable {B K Ω : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Shortening and appending a rectangle across a square, with width as
the first spatial argument. The outer dimensions include both end sides. -/
structure Gluing (C : B → ℕ → ℕ → K) : Prop where
  cut : ∀ p n w v, 2 ≤ n → n ≤ w → w ≤ v → C p v n ≤ C p w n
  join : ∀ p n w v, 2 ≤ n → n ≤ w → n ≤ v →
    C p w n * (C p v n * C p n n) ≤ C p (w + (v - n)) n

/-- Here H x w n is a horizontal crossing at offset x and V x n is
the transverse crossing of the square of side n at x. Use the class of
increasing finite cylinder events for `good`. -/
theorem gluing_of_harris
    (P : B → Set Ω → K) (H : ℕ → ℕ → ℕ → Set Ω) (V : ℕ → ℕ → Set Ω)
    (good : Set Ω → Prop)
    (nonneg : ∀ p A, 0 ≤ P p A)
    (mono : ∀ p A D, A ⊆ D → P p A ≤ P p D)
    (harris : ∀ p A D, good A → good D → P p A * P p D ≤ P p (A ∩ D))
    (inter : ∀ A D, good A → good D → good (A ∩ D))
    (hor : ∀ x w n, 2 ≤ n → n ≤ w → good (H x w n))
    (ver : ∀ x n, 2 ≤ n → good (V x n))
    (shift : ∀ p x w n, 2 ≤ n → n ≤ w → P p (H 0 w n) ≤ P p (H x w n))
    (swap : ∀ p x n, 2 ≤ n → P p (H 0 n n) ≤ P p (V x n))
    (crop : ∀ n w v, 2 ≤ n → n ≤ w → w ≤ v → H 0 v n ⊆ H 0 w n)
    (stitch : ∀ n w v, 2 ≤ n → n ≤ w → n ≤ v →
      H 0 w n ∩ (H (w-n) v n ∩ V (w-n) n) ⊆ H 0 (w + (v-n)) n) :
    Gluing (fun p w n => P p (H 0 w n)) := by
  refine ⟨fun p n w v hn hw hv => mono p _ _ (crop n w v hn hw hv), ?_⟩
  intro p n w v hn hw hv
  have hf := hor (w-n) v n hn hv
  have hg := ver (w-n) n hn
  have pair := (mul_le_mul (shift p (w-n) v n hn hv) (swap p (w-n) n hn)
    (nonneg p _) (nonneg p _)).trans (harris p _ _ hf hg)
  exact ((mul_le_mul_of_nonneg_left pair (nonneg p _)).trans
    (harris p _ _ (hor 0 w n hn hw) (inter _ _ hf hg))).trans
      (mono p _ _ (stitch n w v hn hw hv))

variable {C : B → ℕ → ℕ → K}

/-- j+1 copies of the seed rectangle and j transverse connectors. -/
theorem chain (G : Gluing C) (p : B) {n d : ℕ} (hn : 2 ≤ n)
    {q : K} (hq : 0 ≤ q) (seed : q ≤ C p (n+d) n) (j : ℕ) :
    q^(2*j+1) ≤ C p (n + (j+1)*d) n := by
  have sq := seed.trans (G.cut p n n (n+d) hn le_rfl (by omega))
  have pair : q^2 ≤ C p (n+d) n * C p n n := by
    rw [pow_two]
    exact mul_le_mul seed sq hq (hq.trans seed)
  induction j with
  | zero => simpa using seed
  | succ j ih =>
    have step := (mul_le_mul ih pair (pow_nonneg hq _) ((pow_nonneg hq _).trans ih)).trans
      (G.join p n (n+(j+1)*d) (n+d) hn (by omega) (by omega))
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add, Nat.succ_mul (j+1) d]
    simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using step

/-- The extension is rounded upward, so the estimate also reaches
the requested aspect at heights that are not multiples of fifteen. -/
def width (n : ℕ) := n + (n+14)/15

def cost (k : ℕ) := 2*(15*(k-1)-1)+1

theorem aspect_bound (G : Gluing C) (p : B) {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {q : K} (hq : 0 ≤ q) (seed : q ≤ C p (width n) n) :
    q^(cost k) ≤ C p (k*n) n := by
  let d := (n+14)/15
  have cover : n ≤ 15*d := by dsimp [d]; omega
  have count : 15*(k-1)-1+1 = 15*(k-1) := by omega
  have hk' : (k-1).succ=k := by omega
  have span : k*n = n+(k-1)*n := by
    rw [Nat.add_comm n, ← Nat.succ_mul, hk']
  have big : k*n ≤ n + (15*(k-1)-1+1)*d := by
    rw [span, count, Nat.mul_comm 15, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cover) _
  exact (chain G p (d := d) hn hq seed (15*(k-1)-1)).trans
    (G.cut p n (k*n) _ hn (by omega) big)

theorem positive (G : Gluing C)
    (narrow : ∀ δ : K, 0 < δ → δ < 1 → ∃ q : K, 0 < q ∧
      ∀ p n, 2 ≤ n → δ ≤ C p n n → q ≤ C p (width n) n) :
    ∀ k : ℕ, 2 ≤ k → ∀ δ : K, 0 < δ → δ < 1 → ∃ q : K, 0 < q ∧
      ∀ p n, 2 ≤ n → δ ≤ C p n n → q ≤ C p (k*n) n := by
  intro k hk δ hd hd'
  obtain ⟨q,hq,seed⟩ := narrow δ hd hd'
  exact ⟨q^(cost k), pow_pos hq _, fun p n hn h =>
    aspect_bound G p hn hk hq.le (seed p n hn h)⟩

theorem at_one (G : Gluing C)
    (narrow : ∀ δ : K, 0 < δ → ∃ e : K, 0 < e ∧ e < 1/2 ∧
      ∀ p n, 2 ≤ n → 1-e ≤ C p n n → 1-δ ≤ C p (width n) n) :
    ∀ k : ℕ, 2 ≤ k → ∀ δ : K, 0 < δ → ∃ e : K, 0 < e ∧ e < 1/2 ∧
      ∀ p n, 2 ≤ n → 1-e ≤ C p n n → 1-δ ≤ C p (k*n) n := by
  intro k hk δ hd
  have cp : (0 : K) < cost k := Nat.cast_pos.mpr (by unfold cost; omega)
  let t := min (δ / cost k) 1
  have tp : 0 < t := lt_min (div_pos hd cp) zero_lt_one
  have tu : t ≤ 1 := min_le_right _ _
  have small : (cost k : K) * t ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ cp).mp (min_le_left _ _)
  obtain ⟨e,he,eh,seed⟩ := narrow t tp
  refine ⟨e,he,eh,?_⟩
  intro p n hn h
  have bernoulli := one_add_mul_le_pow (show (-2 : K) ≤ -t by linarith) (cost k)
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at bernoulli
  exact ((sub_le_sub_left small 1).trans bernoulli).trans
    (aspect_bound G p hn hk (sub_nonneg.mpr tu) (seed p n hn h))

#print axioms gluing_of_harris
#print axioms positive
#print axioms at_one

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect

import KiwiLean.R412.StarTuples
import Mathlib.Data.Nat.Log

/-!
# R412 §7: simultaneous weighted anti-concentration on stars

The tests may use different finite stars and scales but must be functions
of the same product grid. For each of them we supply an assignment
realization and a private-coordinate witness for each possible active
point. Local ball density is the only weight input apart from the
individual bound. The tuple length is explicit and logarithmic.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Tuples
open PrivateGrid

variable {X Ω A : Type*} [DecidableEq Ω] {m : ℕ}

/-- Different tests may use different vertex, edge and leaf-index types.
The constructor packages the actual balancing and padding conditions,
not a probabilistic assertion. -/
inductive StarTest (d : X → X → ℝ) (aux : Finset X) (K r : ℝ)
    (R : (Ω → Fin m) → X → X → Prop) : Prop
  | mk {V E J : Type} [Fintype E] (T : SplitTree V E) (o : V) (leaf : J → V) (e : E)
      (a b : J) (z : X → (Ω → Fin m) → E → ℝ) (bin : ℝ → Set ℝ)
      (hsep : T.side e (leaf a) ≠ T.side e (leaf b))
      (hbin : ∀ t, ∀ u ∈ bin t, ∀ v ∈ bin t, |u-v| ≤ r)
      (hf : T.follows o leaf e a b z bin R)
      (hp : T.padded o leaf e a b z d aux K r)

variable [Fintype Ω] [Nonempty Ω]

theorem StarTest.tuples {d : X → X → ℝ} {aux : Finset X} {K r : ℝ}
    {R : (Ω → Fin m) → X → X → Prop} {n : ℕ}
    (h : StarTest d aux K r R) (hm : 0 < m) (hn : 0 < n) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hgrid : ∀ x y, d x y ≤ 24*K*m*r) :
    TupleBound R (fun S x => factor K r (nearest d aux S x)) n := by
  cases h with
  | mk T o leaf e a b z bin hsep hbin hf hp =>
    exact T.assignment_tuple_bound o leaf e a b z bin R d aux hm hn hK hr hsep hbin hf hgrid hp

variable [Fintype X] [Fintype A]

def depth (tests points : ℕ) := Nat.log 4 (2 * tests * points) + 1

def budget (K B : ℝ) (l tests points extra : ℕ) :=
  ((depth tests points:ℝ) + extra) * ((1+80*K*l)*B)

private theorem depth_budget {K B : ℝ} (hK : 0 ≤ K) (hB : 0 < B)
    (l t p a : ℕ) : B ≤ budget K B l t p a := by
  have hn : (1:ℝ) ≤ depth t p := by exact_mod_cast (show 1 ≤ depth t p by unfold depth; omega)
  have hc : (0:ℝ) ≤ 80*K*l := by positivity
  have ha : (0:ℝ) ≤ a := by positivity
  unfold budget
  exact le_trans (le_mul_of_one_le_left hB.le (show 1 ≤ 1 + 80*K*l by linarith))
    (le_mul_of_one_le_left (by positivity) (by linarith))

theorem weighted_bins (hm : 0 < m) (d : X → X → ℝ) (aux : Finset X)
    (w : A → X → ℝ) (R : A → (Ω → Fin m) → X → X → Prop) (r : A → ℝ)
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 < B) (hr : ∀ i, 0 < r i)
    (hw : ∀ i x, 0 ≤ w i x) (hw' : ∀ i x, w i x ≤ B)
    (hrel : ∀ i, Clustered (R i)) (ht : ∀ i, StarTest d aux K (r i) (R i))
    (hgrid : ∀ i x y, d x y ≤ 24*K*m*r i) (hb : ∀ i, BallBound (w i) d (r i) B)
    (l : ℕ) (hd : ∀ i x y, d x y ≤ 2^l * r i) :
    2 * mass (overload w R
      (4 * budget K B l (Fintype.card A) (Fintype.card X) aux.card)) ≤
      Fintype.card (Ω → Fin m) := by
  let n := depth (Fintype.card A) (Fintype.card X)
  let C := budget K B l (Fintype.card A) (Fintype.card X) aux.card
  let F (i : A) (S : Finset X) (x : X) := factor K (r i) (nearest d aux S x)
  have hn : 0 < n := Nat.succ_pos _
  have hc : B ≤ C := depth_budget hK hB _ _ _ _
  apply half_success w R F (n := n) (hB.trans_le hc) hw hrel
    (fun i _ _ => factor_nonneg hK (hr i).le)
    (fun i => growth_of_balls _ _ hK (hr i) hB.le (hw i) (hb i) l (hd i) aux n)
    (fun i => (ht i).tuples hm hn hK (hr i).le (hgrid i))
  have hsum : ∑ i, ∑ x, w i x ≤ ∑ _i : A, ∑ _x : X, B :=
    sum_le_sum fun i _ => sum_le_sum fun x _ => hw' i x
  simp only [sum_const,card_univ,nsmul_eq_mul] at hsum
  have hlog : 2 * (Fintype.card A:ℝ) * (Fintype.card X:ℝ) ≤ (4:ℝ)^(n+1) := by
    have hu : 2 * Fintype.card A * Fintype.card X < 4^n :=
      Nat.lt_pow_succ_log_self (by decide) _
    exact_mod_cast hu.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  calc
    _ ≤ (2 * (Fintype.card A:ℝ) * (Fintype.card X:ℝ))*B := by linarith
    _ ≤ (4:ℝ)^(n+1) * C := mul_le_mul hlog hc hB.le (by positivity)

end KiwiLean.R412.Tuples

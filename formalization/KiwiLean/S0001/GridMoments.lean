import KiwiLean.S0001.SetSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace KiwiLean.S0001.Grid
noncomputable section
variable {V : Type*} [Fintype V]

/-- Integration against a finite (possibly unnormalised) weight. -/
def weighted (w f : V → ℝ) : ℝ := ∑ x, w x * f x

lemma weighted_const (w : V → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    weighted w (fun _ => c) = c := by simp [weighted, ← Finset.sum_mul, hw]

lemma weighted_add (w f g : V → ℝ) :
    weighted w (fun x => f x + g x) = weighted w f + weighted w g := by
  simp [weighted, mul_add, Finset.sum_add_distrib]

lemma weighted_sub (w f g : V → ℝ) :
    weighted w (fun x => f x - g x) = weighted w f - weighted w g := by
  simp [weighted, mul_sub, Finset.sum_sub_distrib]

lemma weighted_scale (w : V → ℝ) (c : ℝ) (f : V → ℝ) :
    weighted w (fun x => c * f x) = c * weighted w f := by
  unfold weighted
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma weighted_mono (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) :
    weighted w f ≤ weighted w g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

/-- A finite convex combination has nonnegative variance. -/
lemma square_weighted_le (w f : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1) :
    (weighted w f)^2 ≤ weighted w (fun x => (f x)^2) := by
  let m := weighted w f
  have hn : 0 ≤ ∑ x, w x * (f x-m)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have he : (∑ x, w x * (f x-m)^2) =
      weighted w (fun x => (f x)^2) - 2*m*weighted w f + m^2 := by
    calc
      _ = ∑ x, (w x * (f x)^2 - (2*m)*(w x*f x) + w x*m^2) :=
        Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hm, one_mul, weighted]
  rw [he] at hn
  dsimp [m] at hn
  linarith

/-- First raw moment of the sum of rewards on the first n observations of a
finite Markov chain, as a function of its initial state. -/
def moment (K : V → V → ℝ) (r : V → ℝ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => r x + weighted (K x) (moment K r n)

/-- Second raw moment. This definition and the comparison below do not require
a pre-established continuous-time stochastic process or a path-space measure. -/
def squareMoment (K : V → V → ℝ) (r : V → ℝ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => (r x)^2 + 2*r x * weighted (K x) (moment K r n) +
      weighted (K x) (squareMoment K r n)

theorem moment_sq_le (K : V → V → ℝ) (r : V → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1) :
    ∀ n x, (moment K r n x)^2 ≤ squareMoment K r n x := by
  intro n
  induction n with
  | zero => intro x; simp [moment, squareMoment]
  | succ n ih =>
    intro x
    have h := (square_weighted_le (K x) (moment K r n) (hK x) (hs x)).trans
      (weighted_mono (K x) (hK x) ih)
    simp only [moment, squareMoment] at ⊢
    linarith [sq (r x + weighted (K x) (moment K r n))]

variable [DecidableEq V]

/-- Probability of missing B at each of the times 0,...,n-1 on the grid. -/
def miss (K : V → V → ℝ) (B : Finset V) (n : ℕ) : V → ℝ :=
  HittingSeries.evolve (SetSeries.step K B) n (fun _ => 1)

lemma miss_succ (K : V → V → ℝ) (B : Finset V) (n : ℕ) (x : V) :
    miss K B (n+1) x = if x ∈ B then 0 else weighted (K x) (miss K B n) := rfl

/-- The statewise second-moment hitting estimate, without a path-space
assumption: only rewards *outside* B have to vanish. -/
theorem square_hit_bound (K : V → V → ℝ) (r : V → ℝ) (B : Finset V)
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1) (hr : ∀ x ∉ B, r x = 0)
    (t : ℝ) : ∀ n x, 4*t*moment K r n x ≤ squareMoment K r n x + 4*t^2*(1-miss K B n x) := by
  intro n
  induction n with
  | zero => intro x; simp [moment, squareMoment, miss, HittingSeries.evolve]
  | succ n ih =>
    intro x
    by_cases h : x ∈ B
    · have h' := moment_sq_le K r hK hs (n+1) x
      rw [miss_succ, ite_eq_left h]
      nlinarith [sq_nonneg (moment K r (n+1) x - 2*t)]
    · have hav := weighted_mono (K x) (hK x) ih
      change weighted (K x) (fun y => (4*t)*moment K r n y) ≤
        weighted (K x) (fun y => squareMoment K r n y + (4*t^2)*(1-miss K B n y)) at hav
      rw [weighted_scale, weighted_add, weighted_scale, weighted_sub, weighted_const _ (hs x)] at hav
      simpa only [moment, squareMoment, miss_succ, ite_eq_right h, hr x h, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_mul, zero_add] using hav

/-- Averaging the hitting estimate over any initial probability distribution. -/
theorem averaged_square_hit_bound (K : V → V → ℝ) (r : V → ℝ) (B : Finset V)
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1) (hr : ∀ x ∉ B, r x = 0)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1) (t : ℝ) (n : ℕ) :
    4*t*weighted w (moment K r n) ≤ weighted w (squareMoment K r n) +
      4*t^2*(1-weighted w (miss K B n)) := by
  have hav := weighted_mono w hw (square_hit_bound K r B hK hs hr t n)
  change weighted w (fun y => (4*t)*moment K r n y) ≤
    weighted w (fun y => squareMoment K r n y + (4*t^2)*(1-miss K B n y)) at hav
  rwa [weighted_scale, weighted_add, weighted_scale, weighted_sub, weighted_const _ hm] at hav

end
end KiwiLean.S0001.Grid

#print axioms KiwiLean.S0001.Grid.averaged_square_hit_bound

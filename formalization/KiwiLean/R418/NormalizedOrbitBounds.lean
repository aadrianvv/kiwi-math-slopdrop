import KiwiLean.R418.AnchoredShuffle
import KiwiLean.R418.ActualOrbitExtension
import Mathlib.Data.Nat.Choose.Bounds

/-! R418 §4: specialize the sharp analytic inequality to the *actual* finite
tuple and set orbit spaces of an oligomorphic action. The anchored shuffle
inequalities (2) and (3) are the remaining substantive inputs. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal

variable {α G : Type*} [Group G] [MulAction G α]

noncomputable def setOrbitSeq (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] (n : ℕ) : ℝ≥0 :=
  (Nat.card (SetOrbits G α n) : ℝ≥0)
noncomputable def tupleOrbitSeq (G α : Type*) [Group G] [MulAction G α] (n : ℕ) : ℝ≥0 :=
  (Nat.card (TupleOrbits G α n) : ℝ≥0) / (n.factorial:ℝ≥0)

private lemma factorial_gap (N j : ℕ) : (N+j).factorial ≤ N.factorial * (N+j)^j := by
  have E := Nat.factorial_mul_descFactorial (Nat.le_add_left j N)
  rw [Nat.add_sub_cancel_right] at E
  exact E ▸ Nat.mul_le_mul_left N.factorial (Nat.descFactorial_le_pow (N+j) j)

private lemma marking_factorial (n b k : ℕ) :
    (shuffleSize n b k).factorial ≤ ((k+1).factorial*(k*n).factorial) *
    (shuffleSize n b k)^b * (shuffleSize n b k).choose (k+1) := by
  let N := shuffleSize n b k
  have E : N = k+1+(k*n+b) := by dsimp [N,shuffleSize]; ring
  have hmk : k+1 ≤ N := by rw [E]; omega
  have hleft : k*n+b ≤ N := by rw [E]; omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hmk
  have hsub : N-(k+1) = k*n+b := by rw [E]; omega
  rw [hsub] at hfac
  have hd : (k*n+b).factorial ≤ (k*n).factorial * N^b :=
    (factorial_gap _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hleft b))
  calc N.factorial = N.choose (k+1) * (k+1).factorial * (k*n+b).factorial := hfac.symm
       _ ≤ N.choose (k+1) * (k+1).factorial * ((k*n).factorial * N^b) := Nat.mul_le_mul_left _ hd
       _ = _ := by ring

/-- Equation (3) alone, in the original orbit spaces, implies the unlabelled
half of Lemma 1. In particular no bounded-gap extension axiom is taken. -/
theorem set_patch_bound_of_shuffle [Infinite α] [DecidableEq α]
    (oligo : ∀ m : ℕ, Finite (SetOrbits G α m)) (s : ℝ) {n : ℕ} (hn : 0 < n) (b : ℕ)
    (raw : ∀ k : ℕ, 0 < k → s^k ≤ (setOrbitSeq G α (shuffleSize n b k) : ℝ) *
      (shuffleSize n b k:ℝ)^b * ((shuffleSize n b k).choose (k+1) : ℝ))
    (hfin : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) :
    s ≤ markerEntropy n * ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply anchored_shuffle_liminf (setOrbitSeq G α) s hn b raw _ hfin
  intro k j hk hj
  let N := shuffleSize n b k
  let : Finite (SetOrbits G α (N+j)) := oligo _
  have ext := unlabelled_orbits_extend (G := G) (α := α) (Nat.le_add_right N j)
  have hpos : 0 < N+j := by dsimp [N,shuffleSize]; omega
  have marks : (N+j).choose N ≤ (N+j)^n := calc
    _ = (N+j).choose j := Nat.choose_symm_add
    _ ≤ (N+j)^j := Nat.choose_le_pow _ _
    _ ≤ _ := Nat.pow_le_pow_right hpos hj
  have := ext.trans (Nat.mul_le_mul_left (Nat.card (SetOrbits G α (N+j))) marks)
  rw [Nat.mul_comm] at this
  change ((Nat.card (SetOrbits G α N):ℕ):ℝ) ≤ ((N+j : ℕ):ℝ)^n * ((Nat.card (SetOrbits G α (N+j)):ℕ):ℝ)
  exact_mod_cast this

/-- Equation (2), already expressed with the local normalized count u=t_n/n!,
implies the labelled half of Lemma 1 for the original group. It has no
extraneous crossing-marker factorial and no assumption on growth at nearby
ranks: monotonicity of the actual tuple orbit counts supplies interpolation. -/
theorem tuple_patch_bound_of_shuffle [Infinite α]
    (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m)) {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n) (b : ℕ)
    (raw : ∀ k : ℕ, 0 < k → ((k+1).factorial:ℝ) * ((k*n).factorial:ℝ) * u^k ≤
      (Nat.card (TupleOrbits G α (shuffleSize n b k)):ℝ))
    (hfin : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) :
    u ≤ markerEntropy n * ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply anchored_shuffle_liminf (tupleOrbitSeq G α) u hn b _ _ hfin
  · intro k hk
    let N := shuffleSize n b k
    have hN : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hw : (N.factorial:ℝ) ≤ (((k+1).factorial:ℝ)*((k*n).factorial:ℝ))*(N:ℝ)^b*(N.choose (k+1):ℝ) := by
      exact_mod_cast marking_factorial n b k
    change u^k ≤ ((Nat.card (TupleOrbits G α N):ℝ)/(N.factorial:ℝ))*(N:ℝ)^b*(N.choose (k+1):ℝ)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hN]
    calc u^k*(N.factorial:ℝ) ≤ u^k * ((((k+1).factorial:ℝ)*((k*n).factorial:ℝ))*(N:ℝ)^b*(N.choose (k+1):ℝ)) :=
           mul_le_mul_of_nonneg_left hw (pow_nonneg hu _)
         _ = (((k+1).factorial:ℝ)*((k*n).factorial:ℝ)*u^k)*(N:ℝ)^b*(N.choose (k+1):ℝ) := by ring
         _ ≤ _ := by gcongr; exact raw k hk
  · intro k j hk hj
    let N := shuffleSize n b k
    have hM : (0:ℝ) < (N+j).factorial := by exact_mod_cast Nat.factorial_pos (N+j)
    have hN : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hpos : 0 < N+j := by dsimp [N,shuffleSize]; omega
    have hwN := (factorial_gap N j).trans (Nat.mul_le_mul_left N.factorial (Nat.pow_le_pow_right hpos hj))
    have hw : ((N+j).factorial:ℝ) ≤ (N.factorial:ℝ)*((N+j : ℕ):ℝ)^n := by exact_mod_cast hwN
    have hm : (Nat.card (TupleOrbits G α N):ℝ) ≤ (Nat.card (TupleOrbits G α (N+j)):ℝ) := by
      exact_mod_cast (labelled_orbits_mono oligo (Nat.le_add_right N j))
    change (Nat.card (TupleOrbits G α N):ℝ)/(N.factorial:ℝ) ≤
      ((N+j : ℕ):ℝ)^n * ((Nat.card (TupleOrbits G α (N+j)):ℝ)/((N+j).factorial:ℝ))
    rw [← mul_div_assoc,div_le_div_iff₀ hN hM]
    calc _ ≤ (Nat.card (TupleOrbits G α (N+j)):ℝ) * ((N.factorial:ℝ) * ((N+j : ℕ):ℝ)^n) :=
           mul_le_mul hm hw (by positivity) (by positivity)
         _ = _ := by ring

end KiwiLean.R418

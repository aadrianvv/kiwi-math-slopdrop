import KiwiLean.R418.MarkerEntropy
import KiwiLean.R418.StrideLowerRate

/-! R418 §4: complete analytic deduction from the finite anchored-shuffle
and bounded-gap extension estimates to the sharp patch bound (1). The
finite shuffles themselves, which require the model-theoretic cut/order
tests, are not assumed as axioms and are not asserted by this module. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal

/-- Size of k blocks, each of n data points and one marker, together with
one end marker and b permanently distinguished points. -/
def shuffleSize (n b k : ℕ) := k*(n+1)+(b+1)

/-- For either tuple counts already divided by n! or unlabelled set counts,
deduce the exact coefficient in Lemma 1 from the finite marking count and
the usual polynomial loss between consecutive admissible sizes. No
subsequence is substituted for the full lower rate. -/
theorem anchored_shuffle_liminf (a : ℕ → ℝ≥0) (s : ℝ) {n : ℕ} (hn : 0 < n) (b : ℕ)
    (anchor : ∀ k : ℕ, 0 < k → s^k ≤ (a (shuffleSize n b k) : ℝ) * (shuffleSize n b k:ℝ)^b *
       ((shuffleSize n b k).choose (k+1) : ℝ))
    (extend : ∀ k j : ℕ, 0 < k → j ≤ n → (a (shuffleSize n b k) : ℝ) ≤
      ((shuffleSize n b k+j : ℕ) : ℝ)^n * (a (shuffleSize n b k+j) : ℝ))
    (finite : liminf (rootRate a) atTop ≠ ⊤) :
    s ≤ markerEntropy n * ((liminf (rootRate a) atTop).toNNReal : ℝ)^(n+1) := by
  let T := n+1+(b+1+n)
  let C := ((n:ℝ)+1)^(b+1)/(n:ℝ)^b
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hEntropy : 0 < markerEntropy n := by dsimp [markerEntropy]; positivity
  apply shuffle_bound_of_liminf a (C := C * (T:ℝ)^(b+n)) (by positivity)
    hEntropy (Nat.succ_pos n) (b+1) (b+n) _ finite
  intro k j hk hj
  let N := shuffleSize n b k
  have hbase : N+j ≤ k*T := by
    change k*(n+1)+(b+1)+j ≤ k*(n+1+(b+1+n))
    rw [Nat.mul_add k (n+1) (b+1+n)]
    have hl := Nat.le_mul_of_pos_left (b+1+n) hk
    omega
  have hb : (N:ℝ)^b ≤ ((k:ℝ)*(T:ℝ))^b := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (Nat.le_add_right N j).trans hbase
  have hn' : ((N+j : ℕ):ℝ)^n ≤ ((k:ℝ)*(T:ℝ))^n := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hbase
  have hc : ((N.choose (k+1):ℕ):ℝ) ≤ C * markerEntropy n^k := by
    simpa only [N, shuffleSize,Nat.add_assoc,C] using marker_count_bound hn k b
  have he : (a N:ℝ) ≤ ((k:ℝ)*(T:ℝ))^n * (a (N+j):ℝ) :=
    (extend k j hk (Nat.le_of_lt_succ hj)).trans
      (mul_le_mul_of_nonneg_right hn' (a (N+j)).property)
  calc s^k ≤ (a N : ℝ) * (N:ℝ)^b * ((N.choose (k+1):ℕ):ℝ) := anchor k hk
       _ ≤ (((k:ℝ)*(T:ℝ))^n * (a (N+j):ℝ)) * (((k:ℝ)*(T:ℝ))^b) * (C * markerEntropy n^k) := by
         apply mul_le_mul _ hc (by positivity) (by positivity)
         exact mul_le_mul he hb (by positivity) (by positivity)
       _ = (C*(T:ℝ)^(b+n)) * (k:ℝ)^(b+n) * markerEntropy n^k * (a (N+j):ℝ) := by
         rw [pow_add,pow_add,mul_pow,mul_pow]; ring
       _ = _ := rfl

end KiwiLean.R418

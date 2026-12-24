import KiwiLean.R418.TupleCodingGrid
import KiwiLean.R418.HiddenOrderGrowth

/-! A fixed-size tuple-coding configuration forces the lower labelled
rate to infinity. A table of side floor(n/D) for a fixed sufficiently
large D already suffices: after paying the anchors the squared cell
supply still defeats the one-factorial normalization. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal

theorem factorial_escape_of_grid_counts (F : ℕ → ℕ) (p l : ℕ)
    (tables : ∀ m n, p+m*l ≤ n → ∃ d ≤ p+m*l, (m^2-n)^(n-d) ≤ F n) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let D := 8*(p+l+1)
  let K := 6*D*(c+1)
  let T := 2*(K^2+2*D+1)
  filter_upwards [eventually_ge_atTop (T*D)] with n hn
  let m := n/D
  let w := m/2
  have hwid : 0 < D := by dsimp [D]; positivity
  have hT : T ≤ m := (Nat.le_div_iff_mul_le hwid).2 hn
  have hm : 0 < m := by dsimp [T] at hT; omega
  have hw : 0 < w := by dsimp [T] at hT; dsimp [w]; omega
  have hK : K^2 ≤ w := by dsimp [T] at hT; dsimp [w]; omega
  have hD : 2*D ≤ w := by dsimp [T] at hT; dsimp [w]; omega
  have hq : m*D ≤ n := Nat.div_mul_le_self n D
  have hn' : 0 < n := (Nat.mul_pos hm hwid).trans_le hq
  have ncap : n ≤ 2*(m*D) := by
    have H : D*m+n%D=n := Nat.div_add_mod n D
    rw [Nat.mul_comm D m] at H
    have hdq := Nat.le_mul_of_pos_left D hm
    have hr := Nat.mod_lt n hwid
    omega
  have mcap : m ≤ 3*w := by dsimp [w]; omega
  have upper : n ≤ 6*D*w := calc
    n ≤ 2*(m*D) := ncap
    _ ≤ 2*((3*w)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mcap)
    _ = _ := by ring
  have anchor : 4*(p+m*l) ≤ n := calc
    4*(p+m*l) ≤ 4*((p+l+1)*m) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.le_mul_of_pos_right p hm])
    _ ≤ m*D := by dsimp [D]; nlinarith only [Nat.zero_le ((p+l+1)*m)]
    _ ≤ n := hq
  obtain ⟨d,hanc,grid⟩ := tables m n (by omega)
  have high : n+w^2 ≤ m^2 := calc
    n+w^2 ≤ (6*D)*w+w^2 := Nat.add_le_add_right upper _
    _ ≤ (3*w)*w+w^2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = (2*w)^2 := by ring
    _ ≤ m^2 := Nat.pow_le_pow_left (by dsimp [w]; omega) _
  have core : w^2 ≤ m^2-n := by omega
  have pos : 0 < m^2-n := (Nat.pow_pos hw).trans_le core
  have base : (c+1)*n ≤ K*w := calc
    (c+1)*n ≤ (c+1)*(6*D*w) := Nat.mul_le_mul_left _ upper
    _ = K*w := by dsimp [K]; ring
  have four : ((c+1)*n)^4 ≤ (m^2-n)^3 := calc
    ((c+1)*n)^4 ≤ (K*w)^4 := Nat.pow_le_pow_left base _
    _ = (K^2)^2*w^4 := by ring
    _ ≤ w^2*w^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK _)
    _ = (w^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left core _
  have product : ((c+1)*n)^n ≤ (m^2-n)^(n-d) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc (((c+1)*n)^n)^4 = (((c+1)*n)^4)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n 4]
         _ ≤ ((m^2-n)^3)^n := Nat.pow_le_pow_left four _
         _ = (m^2-n)^(3*n) := (pow_mul ..).symm
         _ ≤ (m^2-n)^(4*(n-d)) := Nat.pow_le_pow_right pos (by omega)
         _ = ((m^2-n)^(n-d))^4 := by rw [pow_mul']
  calc n.factorial*c^n ≤ n^n*c^n := Nat.mul_le_mul_right _ n.factorial_le_pow
       _ = (n*c)^n := (mul_pow ..).symm
       _ < ((c+1)*n)^n := Nat.pow_lt_pow_left (by nlinarith only [hn']) hn'.ne'
       _ ≤ F n := product.trans grid

/-- An actual quadratic supply of distinguishable singleton cells after
a linear anchor cost forces the normalized labelled lower rate to infinity.
This applies to literal formula grids and to independent finite switches. -/
theorem anchored_grids_liminf_top {α : Type*} (G : Subgroup (Equiv.Perm α)) (p l : ℕ)
    (counts : ∀ m n, p+m*l ≤ n → ∃ d ≤ p+m*l,
      (m^2-n)^(n-d) ≤ Nat.card (TupleOrbits G α n)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_grid_counts F p l counts c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

/-- The non-model-theoretic half of the reduction to monadic NIP:
actual finite instances of the tuple-coding formula contradict finite
lower labelled growth. The implication from failure of monadic NIP to
those finite instances is the distinct BL theorem, not assumed as an
axiom of this file. -/
theorem formula_grids_liminf_top {α : Type*} (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (GridVariables p a b))
    (grids : ∀ m, Nonempty (FormulaGrid G φ m)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  have counts (m n : ℕ) (room : p+m*(a+b) ≤ n) :
      ∃ d ≤ p+m*(a+b), (m^2-n)^(n-d) ≤ F n := by
    let : Finite (TupleOrbits G α n) := oligo _
    exact formula_grid_tuple_bound G (grids m).some room
  exact anchored_grids_liminf_top G p (a+b) counts

#print axioms factorial_escape_of_grid_counts
#print axioms formula_grids_liminf_top
end KiwiLean.R418

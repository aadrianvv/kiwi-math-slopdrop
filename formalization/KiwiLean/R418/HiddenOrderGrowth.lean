import KiwiLean.R418.HiddenParameterOrder
import KiwiLean.R418.NormalizedOrbitBounds

/-! From the finite parameter-order tables to the infinite *lower*
labelled rate. The interpolation below proves dominance at every
sufficiently large n, not just at multiples of the parameter width. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal

private theorem factorial_dominates_scaled_power (c p m : ℕ) (large : 4*(p+1+c) ≤ m) :
    (c*m)^p < m.factorial := by
  let h := m/2
  have hm : h ≤ m := Nat.div_le_self _ _
  have cap : m ≤ 2*(h+1) := by dsimp [h]; omega
  have hc : 2*c ≤ h+1 := by dsimp [h]; omega
  have gap : 2*p < m-h := by dsimp [h]; omega
  have hh : 1 < h+1 := by dsimp [h]; omega
  have base : c*m ≤ (h+1)^2 := calc
    c*m ≤ c*(2*(h+1)) := Nat.mul_le_mul_left _ cap
    _ = (2*c)*(h+1) := by ring
    _ ≤ (h+1)*(h+1) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring
  calc (c*m)^p ≤ ((h+1)^2)^p := Nat.pow_le_pow_left base p
       _ = (h+1)^(2*p) := by rw [pow_mul]
       _ < (h+1)^(m-h) := Nat.pow_lt_pow_right hh gap
       _ ≤ h.factorial*(h+1)^(m-h) := Nat.le_mul_of_pos_left _ h.factorial_pos
       _ ≤ m.factorial := by
         simpa only [show h+(m-h)=m by omega] using (Nat.factorial_mul_pow_le_factorial (m := h) (n := m-h))

/-- On every large size, not only the aligned packet sizes, the orbit
count F exceeds n! times any preassigned exponential. -/
theorem factorial_escape_of_order_tables (F : ℕ → ℕ) {d : ℕ} (width : 0 < d)
    (mono : Monotone F) (bound : ∀ m : ℕ, m.factorial^m ≤ F (m*d) * (m*d)^(m*d)) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let C := (2*d)*(c+1)
  let p := 4*d
  let T := 4*(p+1+C)
  filter_upwards [eventually_ge_atTop ((T+1)*d)] with n hn
  let m := n/d
  let q := m*d
  have hT : T+1 ≤ m := (Nat.le_div_iff_mul_le width).2 hn
  have hm : 0 < m := by omega
  have hq : q ≤ n := Nat.div_mul_le_self n d
  have hpos : 0 < q := Nat.mul_pos hm width
  have hn' : 0 < n := hpos.trans_le hq
  have len : n ≤ 2*q := by
    have H : d*m+n%d=n := Nat.div_add_mod n d
    have He : q+n%d=n := by simpa only [q,Nat.mul_comm d m] using H
    have hdq : d ≤ q := Nat.le_mul_of_pos_left _ hm
    have hr := Nat.mod_lt n width
    omega
  have scaled : n*(c+1) ≤ C*m := calc
    n*(c+1) ≤ (2*q)*(c+1) := Nat.mul_le_mul_right _ len
    _ = C*m := by dsimp [C,q]; ring
  have nbase : n ≤ C*m := (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)).trans scaled
  have ncbase : n*c ≤ C*m := (Nat.mul_le_mul_left n (Nat.le_succ c)).trans scaled
  have powSize : 2*n ≤ p*m := (Nat.mul_le_mul_left 2 len).trans_eq (by dsimp [p,q]; ring)
  have posBase : 0 < C*m := hn'.trans_le nbase
  by_contra! small
  have hi := (mono hq).trans small
  have hqq : q^q ≤ n^n := (Nat.pow_le_pow_left hq q).trans (Nat.pow_le_pow_right hn' hq)
  have contradiction : m.factorial^m ≤ (C*m)^(p*m) := calc
    m.factorial^m ≤ F q*q^q := bound m
    _ ≤ (n.factorial*c^n)*n^n := Nat.mul_le_mul hi hqq
    _ ≤ (n*c)^n*n^n := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ n.factorial_le_pow)
    _ ≤ (C*m)^n*(C*m)^n := Nat.mul_le_mul (Nat.pow_le_pow_left ncbase n) (Nat.pow_le_pow_left nbase n)
    _ = (C*m)^(2*n) := by rw [two_mul,pow_add]
    _ ≤ (C*m)^(p*m) := Nat.pow_le_pow_right posBase powSize
  have H := Nat.pow_lt_pow_left (factorial_dominates_scaled_power C p m (show T ≤ m by omega)) hm.ne'
  rw [←pow_mul] at H
  exact contradiction.not_gt H

/-- A fixed first-order formula ordering arbitrarily long freely
reorderable finite sets forces the actual normalized labelled root
liminf to equal infinity in the original group action. b may even vary
with the finite configuration; no Stirling asymptotics are assumed. -/
theorem hidden_parameter_order_liminf_top {α : Type*} [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) {k : ℕ} (φ : (actionLanguage G).Formula (Fin k ⊕ Bool))
    (ordered : ∀ m : ℕ, ∃ (b : Fin k → α) (t : Fin m → α),
      (∀ i j, comparisonAt G φ b (t i) (t j) ↔ i < j) ∧
      ∀ σ : Equiv.Perm (Fin m), MatchOrbit G ∅ t (t ∘ σ)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  have raw (m : ℕ) : m.factorial^m ≤ F (m*(1+k)) * (m*(1+k))^(m*(1+k)) := by
    let : Finite (TupleOrbits G α (m*(1+k))) := oligo _
    obtain ⟨b,t,hs,hf⟩ := ordered m
    exact hidden_parameter_order_bound G b t φ hs hf
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_order_tables F (show 0<1+k by omega) (labelled_orbits_mono oligo) raw c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

#print axioms factorial_escape_of_order_tables
#print axioms hidden_parameter_order_liminf_top
end KiwiLean.R418

import KiwiLean.R404.TriangularArmIndependence

/-! R404: quantitative two-site arm control and the radial summation
needed for the core-count second moment. Only the single full-plane
arm upper bound is assumed. The actual two-site product bound,
integer layer counts and the summability exponent are proved. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def armPairConstant (K : ℝ) : ℝ :=
  max ((4 : ℝ) ^ (2*armExponent)) (K^2 * (8 : ℝ) ^ (2*armExponent))

theorem armPairConstant_pos (K : ℝ) : 0 < armPairConstant K :=
  (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).trans_le (le_max_left _ _)

/-- Pair bound including the diagonal and separations smaller than four
where the shortened arm radius is zero. -/
theorem fullPlaneArm_pair_decay (p : Set.Icc (0 : ℝ) 1) {K : ℝ} (hK : 0 ≤ K)
    (x y : Site) (R : ℕ) (hR : latticeDist x y / 4 ≤ R)
    (harm : ∀ (x : Site) (L : ℕ), 0 < L → L ≤ R →
      (siteLaw p).real (fullPlaneArm x L) ≤ K * (L : ℝ) ^ (-armExponent)) :
    (siteLaw p).real (fullPlaneArm x R ∩ fullPlaneArm y R) ≤
      armPairConstant K * (1+(latticeDist x y : ℝ)) ^ (-(2*armExponent)) := by
  let d := latticeDist x y
  let b := 1+(d : ℝ)
  have hb : 0 < b := by unfold b; positivity
  change _ ≤ armPairConstant K * b ^ (-(2*armExponent))
  by_cases hd : d < 4
  · have hb4 : b ≤ 4 := by
      unfold b
      exact_mod_cast (show 1+d ≤ 4 by omega)
    have hcomp := Real.rpow_le_rpow_of_nonpos hb hb4 (by norm_num [armExponent] :
      -(2*armExponent) ≤ 0)
    calc
      _ ≤ 1 := measureReal_le_one
      _ = (4 : ℝ) ^ (2*armExponent) * (4 : ℝ) ^ (-(2*armExponent)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul (le_max_left _ _) hcomp (by positivity) (armPairConstant_pos K).le
  · have hd₄ : 4 ≤ d := Nat.le_of_not_gt hd
    have hxy : x ≠ y := by
      intro h
      subst y
      have hh : d = 0 := latticeDist_self x
      omega
    let l := d/4
    have hl : 0 < l := by unfold l; omega
    have hbl : b/8 ≤ (l : ℝ) := by
      unfold b
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact_mod_cast (show 1+d ≤ l*8 by unfold l; omega)
    have hpow : (l : ℝ) ^ (-armExponent) ≤ (8 : ℝ) ^ armExponent * b ^ (-armExponent) := by
      calc
        _ ≤ (b/8) ^ (-armExponent) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbl (by norm_num [armExponent])
        _ = _ := by
          rw [Real.div_rpow hb.le (by norm_num : (0 : ℝ) ≤ 8),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul, mul_comm]
    have hprod := fullPlaneArm_inter_le_quarter_product p hxy hR
    change _ ≤ (siteLaw p).real (fullPlaneArm x l) * (siteLaw p).real (fullPlaneArm y l) at hprod
    refine hprod.trans ?_
    have hcomp (z : Site) : (siteLaw p).real (fullPlaneArm z l) ≤
        K * ((8 : ℝ)^armExponent * b^(-armExponent)) :=
      (harm z l hl hR).trans (mul_le_mul_of_nonneg_left hpow hK)
    have hh := mul_le_mul (hcomp x) (hcomp y) measureReal_nonneg (by positivity)
    refine hh.trans ?_
    calc
      _ = K^2 * ((8 : ℝ)^armExponent * (8 : ℝ)^armExponent) *
          (b^(-armExponent) * b^(-armExponent)) := by ring
      _ = K^2 * (8 : ℝ)^(2*armExponent) * b^(-(2*armExponent)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 8), ← Real.rpow_add hb]
        simp only [two_mul, neg_add_rev]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

def latticeLayer (x : Site) (n : ℕ) : Set Site :=
  {y | latticeDist x y = n}

theorem latticeLayer_succ_eq (x : Site) (n : ℕ) :
    latticeLayer x (n+1) = boxAround x (n+1) \ boxAround x n := by
  ext y
  change latticeDist x y = n+1 ↔ latticeDist x y ≤ n+1 ∧ ¬ latticeDist x y ≤ n
  omega

theorem finite_latticeLayer (x : Site) (n : ℕ) : (latticeLayer x n).Finite :=
  (finite_boxAround x n).subset fun _ hy => le_of_eq hy

theorem ncard_latticeLayer_succ (x : Site) (n : ℕ) :
    (latticeLayer x (n+1)).ncard = 8*(n+1) := by
  have he : boxAround x n ⊆ boxAround x (n+1) := fun _ hy => Nat.le_succ_of_le hy
  have hh := Set.ncard_sdiff_add_ncard_of_subset he (finite_boxAround x (n+1))
  rw [← latticeLayer_succ_eq, ncard_boxAround, ncard_boxAround] at hh
  have hc : (2*n+1)^2 + 8*(n+1) = (2*(n+1)+1)^2 := by ring
  omega

theorem ncard_latticeLayer_le (x : Site) (n : ℕ) : (latticeLayer x n).ncard ≤ 8*(n+1) := by
  cases n with
  | zero =>
    have he : latticeLayer x 0 = {x} := by
      ext y
      constructor
      · intro h
        by_contra hn
        have hne : x ≠ y := Ne.symm hn
        exact (Nat.ne_of_gt (latticeDist_pos_of_ne hne)) h
      · intro h
        rw [Set.mem_singleton_iff.mp h]
        exact latticeDist_self x
    simp [he]
  | succ n =>
    rw [ncard_latticeLayer_succ]
    omega

/-- Summation of the exact loss of two arm powers. Each distance layer
has O(k+1) sites; no asymptotic continuum spacing is assumed. -/
theorem lattice_decay_sum_le (A : Finset Site) (x : Site) (R : ℕ)
    (hA : ∀ y ∈ A, latticeDist x y ≤ R) :
    (∑ y ∈ A, (1+(latticeDist x y : ℝ)) ^ (-(2*armExponent))) ≤
      8 * ((R : ℝ)+1) ^ (2-2*armExponent) := by
  let f (n : ℕ) := (1+(n : ℝ)) ^ (-(2*armExponent))
  have hm : ∀ y ∈ A, latticeDist x y ∈ Finset.range (R+1) :=
    fun y hy => Finset.mem_range.mpr (Nat.lt_succ_of_le (hA y hy))
  change (∑ y ∈ A, f (latticeDist x y)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' hm f]
  calc
    _ ≤ ∑ _n ∈ Finset.range (R+1), 8 * ((R : ℝ)+1) ^ (1-2*armExponent) := by
      apply Finset.sum_le_sum
      intro n hn
      let F := A.filter fun y => latticeDist x y = n
      have hF : (F : Set Site) ⊆ latticeLayer x n := fun _ hy => (Finset.mem_filter.mp hy).2
      have hcard := (Set.ncard_le_ncard hF (finite_latticeLayer x n)).trans (ncard_latticeLayer_le x n)
      rw [Set.ncard_coe_finset] at hcard
      change (∑ _y ∈ F, f n) ≤ _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard' : (F.card : ℝ) ≤ 8 * (1+(n : ℝ)) := by
        exact_mod_cast (show F.card ≤ 8*(1+n) by simpa [Nat.add_comm] using hcard)
      have hn' : 1+(n : ℝ) ≤ (R : ℝ)+1 := by
        have hnR : n ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        exact_mod_cast (show 1+n ≤ R+1 by omega)
      refine (mul_le_mul_of_nonneg_right hcard' (by unfold f; positivity)).trans ?_
      calc
        _ = 8*((1+(n : ℝ)) ^ (1-2*armExponent)) := by
          rw [mul_assoc, show (1+(n : ℝ)) * f n = (1+(n : ℝ)) ^ (1-2*armExponent) from by
            unfold f
            conv_lhs => lhs; rw [← Real.rpow_one (1+(n : ℝ))]
            rw [← Real.rpow_add (by positivity), sub_eq_add_neg]]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hn' (by norm_num [armExponent])) (by norm_num)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_left_comm]
      rw [show ((R : ℝ)+1) * ((R : ℝ)+1) ^ (1-2*armExponent) =
          ((R : ℝ)+1) ^ (2-2*armExponent) from by
        conv_lhs => lhs; rw [← Real.rpow_one ((R : ℝ)+1)]
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring]

#print axioms fullPlaneArm_pair_decay
#print axioms ncard_latticeLayer_succ
#print axioms lattice_decay_sum_le

end KiwiLean.R404.Triangular

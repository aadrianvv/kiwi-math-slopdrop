import KiwiLean.R404.CutEvents

/-! First choose the relative corner scale, then the relative mesh
spacing. Uniformly at all large radii the bad-cut probability can
be made arbitrarily small. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal Nolin.Gates
open scoped Classical

private theorem corner_price {ε : ℝ} (pos : 0 < ε) :
    ∃ A : ℕ, 8 ≤ A ∧ ∀ᶠ R : ℕ in atTop,
      (siteLaw critical).real (⋃ z ∈ corners R, cornerEvent z (R/A) R) ≤ ε/2 := by
  obtain ⟨K,kp,arm⟩ := anywhere_small (ε:=ε/16) (by positivity)
  let A := 16*K
  have ap : 8 ≤ A := by unfold A; omega
  refine ⟨A,ap,?_⟩
  filter_upwards [eventually_ge_atTop (A*20)] with R size
  let r := R/A
  have rp : 20 ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr (by rwa [mul_comm])
  have big := Nat.le_mul_of_pos_left r kp
  have up : K*(2*r) < R/4 := by
    have low : 16*K*r ≤ R := Nat.mul_div_le R A
    rw [mul_assoc] at low
    rw [← mul_assoc,mul_comm K 2,mul_assoc]
    omega
  have each (z : Site) : (siteLaw critical).real (cornerEvent z r R) ≤ ε/8 := by
    have p := arm z (2*r) (R/4) (by omega) up
    exact ((measureReal_union_le ..).trans (add_le_add p ((flip_le _).trans p))).trans (by linarith)
  apply (measureReal_biUnion_finset_le ..).trans
  apply (Finset.sum_le_sum (fun z _ => each z)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have count : ((corners R).card:ℝ) ≤ 4 := by exact_mod_cast corners_card R
  nlinarith

private theorem straight_price {ε : ℝ} (pos : 0 < ε) {A : ℕ} (ap : 8 ≤ A) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ᶠ R : ℕ in atTop,
      Mesh R (R/n) (R/A) n ∧
      (siteLaw critical).real (⋃ z ∈ brink R (R/n) n, collision z (4*(R/n)) (R/A)) ≤ ε/2 := by
  have pa : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  obtain ⟨K,kp,N,np,price⟩ := collision_bound (ε:=ε/(10304*A)) (by positivity)
  let n := A*(8*K)
  have size : 32 ≤ n := (show 32 ≤ 8*8 by decide).trans (Nat.mul_le_mul ap (by omega))
  refine ⟨n,size,?_⟩
  filter_upwards [eventually_ge_atTop (n*N)] with R big
  let m := R/n
  let r := R/A
  have mp : N ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by rwa [mul_comm])
  have mp' : 1 ≤ m := by omega
  have rp : 8*K*m ≤ r := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr
    rw [mul_comm _ A,← mul_assoc]
    exact Nat.mul_div_le R n
  have less : K*(4*m) < r := by
    rw [mul_assoc] at rp
    rw [←mul_assoc,mul_comm K 4,mul_assoc]
    have := Nat.mul_pos kp mp'
    omega
  have wide := Nat.le_mul_of_pos_left (4*m) kp
  have nr : n*m ≤ R := Nat.mul_div_le R n
  have bound : R < n*(m+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp (Nat.lt_succ_self m)
  have grid : 2*R ≤ 160*n*m := by
    have := Nat.le_mul_of_pos_right n mp'
    rw [mul_add,mul_one] at bound
    rw [mul_assoc]
    omega
  refine ⟨⟨mp',by omega,wide.trans less.le,
    (Nat.mul_le_mul_right r ap).trans (Nat.mul_div_le R A),grid⟩,?_⟩
  have rpos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have low : (n:ℝ)*m ≤ 2*A*r := by
    have boundR : R < A*(r+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < A)).mp (Nat.lt_succ_self r)
    rw [mul_add,mul_one] at boundR
    have := Nat.le_mul_of_pos_right A (show 1 ≤ r by omega)
    exact_mod_cast (show n*m ≤ 2*A*r by rw [mul_assoc 2]; omega)
  have each (z : Site) : (siteLaw critical).real (collision z (4*m) r) ≤ ε/(2*(644*n)) := by
    apply le_of_mul_le_mul_left _ rpos
    apply (price z (4*m) r (by omega) less).trans
    push_cast
    field_simp
    linarith only [low]
  apply (measureReal_biUnion_finset_le ..).trans
  apply (Finset.sum_le_sum (fun z _ => each z)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have count : ((brink R m n).card:ℝ) ≤ 644*n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (cutGrid_card R m n)
  exact (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ ε/(2*(644*n)))).trans (by field_simp; exact le_rfl)

theorem unsafe_price {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ᶠ R : ℕ in atTop, ∃ r : ℕ,
      Mesh R (R/n) r n ∧ (siteLaw critical).real (unsafeCut R (R/n) r n) ≤ ε := by
  obtain ⟨A,ap,corner⟩ := corner_price pos
  obtain ⟨n,np,side⟩ := straight_price pos ap
  refine ⟨n,np,?_⟩
  filter_upwards [corner,side] with R low high
  exact ⟨R/A,high.1,((measureReal_union_le _ _).trans (add_le_add low high.2)).trans (by linarith)⟩

#print axioms unsafe_price
end KiwiLean.R404.Triangular.Shore

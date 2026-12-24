import KiwiLean.R404.MomentMeasure

/-! # Uniform estimates over a fixed physical window -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open Real

theorem support_radius (D : Finset Site) {γ : ℝ} (gp : 0 < γ) :
    ∃ H : ℝ, 2 ≤ H ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ i ∈ support ⌊γ*R⌋₊ D,
      latticeDist 0 i ≤ ⌊H*R⌋₊ := by
  let M := D.sup siteRadius
  refine ⟨((M:ℝ)+2)*(γ+1),by nlinarith [Nat.cast_nonneg (α:=ℝ) M],?_⟩
  intro R one i hi
  let r := ⌊γ*R⌋₊
  obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
  have far : latticeDist (corner r j) i ≤ r :=
    (Set.Finite.mem_toFinset (finite_boxAround (corner r j) r)).mp (Finset.mem_filter.mp h).1
  have c : siteRadius j ≤ M := Finset.le_sup (f:=siteRadius) hj
  have axis (x : ℤ) (hx : x.natAbs ≤ M) : (x*((r:ℤ)+1)).natAbs ≤ M*(r+1) := by
    rw [Int.natAbs_mul,show ((r:ℤ)+1).natAbs = r+1 by omega]
    exact Nat.mul_le_mul_right _ hx
  have m : latticeDist 0 (corner r j) ≤ M*(r+1) := by
    rw [latticeDist,sub_zero]
    exact max_le (axis _ ((le_max_left ..).trans c)) (axis _ ((le_max_right ..).trans c))
  have dist : latticeDist 0 i ≤ (M+2)*(r+1) := by
    have := latticeDist_triangle 0 (corner r j) i
    rw [Nat.add_mul]
    omega
  have near : (r:ℝ)+1 ≤ (γ+1)*R := by
    have le : (r:ℝ) ≤ γ*R := Nat.floor_le (mul_nonneg gp.le (zero_le_one.trans one))
    linarith
  apply dist.trans
  apply Nat.le_floor
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left near (by positivity)

def spacedProbe (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (k : ℕ) (η t : ℝ) (i : ℕ) :=
  let R := meshRadius i
  (factor R)^k * thin ⌊η*R⌋₊ (support ⌊γ*R⌋₊ D)
    (prob (microRadius e R) (guard S B γ t i)) k ∅

theorem window {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e γ : ℝ} (ep : 0 < e) (gp : 0 < γ) (D : Finset Site) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ (S : Finset Index) (B : Finset Site) (k : ℕ) (t : ℝ),
      probe e γ S B D k t i ≤ C^k * k.factorial ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → 1 ≤ η*meshRadius i →
      probe e γ S B D k t i - spacedProbe e γ S B D k η t i ≤
        (k:ℝ)*k*(9*η^(3/4:ℝ))*(C^k*k.factorial) := by
  obtain ⟨K,k1,fr⟩ := frozen_order dp order
  obtain ⟨H,h2,bound⟩ := support_radius D gp
  have hp : 0 < H := by linarith
  let C := max 1 (budget K * factorBudget e H)
  refine ⟨C,le_max_left _ _,?_⟩
  filter_upwards [mesh_big.eventually (eventually_ge_atTop (2/e))] with i big
  intro S B k t
  let R := meshRadius i
  let W := support ⌊γ*R⌋₊ D
  let T := ⌊H*R⌋₊
  let n := microRadius e R
  let p := prob n (guard S B γ t i)
  have one : 1 ≤ R := by unfold R meshRadius;linarith [Nat.cast_nonneg (α:=ℝ) i]
  have low : 2 ≤ e*R := by rw [mul_comm];exact (div_le_iff₀ ep).mp big
  have size : R ≤ (T:ℝ) := by
    have hi : H*R < (T:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith only [one,hi,h2]
  have tp : 1 ≤ T := by exact_mod_cast one.trans size
  have high : (T:ℝ) ≤ H*R := Nat.floor_le (mul_nonneg hp.le (mesh_pos i).le)
  have bp := zero_le_one.trans (budget_one k1)
  have fp : 0 ≤ factor R := (factor_pos i).le
  have b : (factor R)^k * ((budget K * capacity n T)^k * (k.factorial:ℝ)) ≤
      C^k * (k.factorial:ℝ) := by
    rw [← mul_assoc,← mul_pow,mul_left_comm (factor R)]
    have fit : budget K * (factor R * capacity n T) ≤ C :=
      (mul_le_mul_of_nonneg_left (capacity_price one ep low high hp) bp).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg bp (mul_nonneg fp (capacity_nn ..))) fit k) (Nat.cast_nonneg _)
  have sub : ∀ j ∈ W, latticeDist 0 j ≤ T := bound one
  have dom : majorant n p := majorant_prob _ _
  refine ⟨(mul_le_mul_of_nonneg_left (factorial_bound k1 fr (le_max_left _ _) dom tp sub k)
    (pow_nonneg fp k)).trans b,?_⟩
  intro η pos η1 ge
  have rp : 1 ≤ ⌊η*R⌋₊ := Nat.le_floor (by simpa using ge)
  have rd := (Nat.floor_le (mul_nonneg pos.le (mesh_pos i).le)).trans
    (mul_le_mul_of_nonneg_left size pos.le)
  have trim := capacity_trim rp pos η1 rd n
  have loss := thin_diff k1 fr (le_max_left _ _) dom tp sub rp (by positivity)
    trim k 0 ∅ le_rfl (fun _ => 0) (by simp)
  simp only [Nat.cast_zero,zero_add,price,Finset.card_empty,pow_zero,Finset.prod_empty,
    one_mul,ladder,Nat.one_ascFactorial] at loss
  unfold probe spacedProbe
  rw [← mul_sub]
  apply (mul_le_mul_of_nonneg_left loss (pow_nonneg fp k)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left b (by positivity)

#print axioms window
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

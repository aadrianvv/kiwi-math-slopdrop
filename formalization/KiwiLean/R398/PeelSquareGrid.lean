import KiwiLean.R398.PeelSquareLeg

/-!
# A uniform finite grid on the two straight chart segments

The step count depends only on the chosen escape aspect. The chart
mesh here is much finer than the distance to the unit circle.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed
open Crosscut

variable {V : Set Site} (D : Pointed V)

def knots (h : ℝ) (K n i : ℕ) : ℂ :=
  if i ≤ n then D.leg h K false ((i:ℝ)/n)
  else D.leg h K true (((2*n-i:ℕ):ℝ)/n)

theorem subdivisions (K : ℕ) : ∃ n : ℕ, 0 < n ∧ 100000000000 ≤ buffer K * (n:ℝ) := by
  obtain ⟨n,lt⟩ := exists_nat_gt (100000000000/buffer K)
  have np := lt_trans (div_pos (by norm_num) (buffer_pos K)) lt
  exact ⟨n,by exact_mod_cast np,by rw [mul_comm];exact ((div_lt_iff₀ (buffer_pos K)).mp lt).le⟩

theorem knots_start (h : ℝ) (K n : ℕ) :
    D.knots h K n 0 = anchor (D.bank h false) h K := by simp [knots,leg_start]

theorem knots_back (h : ℝ) (K : ℕ) {n i : ℕ} (np : 0 < n) (le : n ≤ i) :
    D.knots h K n i = D.leg h K true (((2*n-i:ℕ):ℝ)/n) := by
  rcases le.eq_or_lt with rfl|lt
  · have nz : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
    rw [knots,ite_eq_left le_rfl,show 2*n-n = n by omega,div_self nz,D.leg_end,D.leg_end]
  · exact ite_eq_right lt.not_ge

theorem knots_end (h : ℝ) (K : ℕ) {n : ℕ} (np : 0 < n) :
    D.knots h K n (2*n) = anchor (D.bank h true) h K := by
  rw [D.knots_back h K np (by omega),Nat.sub_self,Nat.cast_zero,zero_div,D.leg_start]

theorem grid_time {n i : ℕ} (np : 0 < n) (le : i ≤ n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast le)⟩

theorem knots_bounds {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (K : ℕ)
    {n i : ℕ} (np : 0 < n) (hi : i ≤ 2*n) :
    ‖D.knots h K n i‖ + buffer K*h ≤ 1 ∧
    dist (D.knots h K n i) D.d ∈ Icc (35*h/24) (31*h/10) := by
  have cmp (c : Bool) {j : ℕ} (le : j ≤ n) :=
    And.intro (D.leg_deep hp hs K c (grid_time np le)) (And.intro
      (D.leg_lower hp hs K c (grid_time np le)) (D.leg_upper hp hs K c (grid_time np le)))
  unfold knots
  split
  · exact cmp false (by assumption)
  · exact cmp true (by omega)

theorem leg_step {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {K n : ℕ} (c : Bool)
    (np : 0 < n) (fine : 100000000000 ≤ buffer K * (n:ℝ)) (i : ℕ) :
    dist (D.leg h K c (((i+1:ℕ):ℝ)/n)) (D.leg h K c ((i:ℝ)/n)) ≤ buffer K*h/10000000000 := by
  have diff (s t : ℝ) : D.leg h K c s - D.leg h K c t =
      (s-t) • (D.joinPoint h - anchor (D.bank h c) h K) := by
    unfold leg
    simp only [Complex.real_smul,Complex.ofReal_sub]
    ring
  have le : dist (D.joinPoint h) (anchor (D.bank h c) h K) ≤ 7*h := by
    refine (dist_triangle _ D.d _).trans ?_
    rw [D.joinPoint_dist hp,dist_comm D.d]
    linarith only [D.anchor_upper hp hs K c,hp]
  rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,← dist_eq_norm,← sub_div,Nat.cast_succ,
    add_sub_cancel_left,abs_of_pos (by positivity),div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [le,hp,mul_le_mul_of_nonneg_right fine hp.le]

theorem knots_step {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {K n : ℕ}
    (np : 0 < n) (fine : 100000000000 ≤ buffer K * (n:ℝ)) {i : ℕ} (hi : i < 2*n) :
    dist (D.knots h K n (i+1)) (D.knots h K n i) ≤ buffer K*h/10000000000 := by
  rcases lt_or_ge i n with lt|le
  · rw [knots,ite_eq_left (show i+1 ≤ n from lt),knots,ite_eq_left lt.le]
    exact D.leg_step hp hs false np fine i
  rw [dist_comm,D.knots_back h K np le,D.knots_back h K np (show n ≤ i+1 by omega)]
  have eq : 2*n-i = 2*n-(i+1)+1 := by omega
  rw [eq]
  exact D.leg_step hp hs true np fine _

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

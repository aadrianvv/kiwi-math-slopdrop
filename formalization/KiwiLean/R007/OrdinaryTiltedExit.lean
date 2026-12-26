import KiwiLean.R007.ExactQuarterOrthant

/-! A slope and one terminal area-difference test can be encoded in
the usual family of integer cut tests. The last label is the repeated
final physical rank with both thresholds imposed simultaneously. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockFourier.Temperature KiwiLean.R007.BlockFourier.MacroBridge
open scoped ENNReal Topology

def tiltedExit (a M r d : ℝ) (m : ℕ) : Set (ArrayPair m) :=
  ordinaryLateComparison a m (slopeThreshold M r) ∩
    {v | d ≤ rdgap m v / (M * sqrt M)}

def exitSlope (θ r : ℝ) : ℝ := r * sqrt θ / sqrt 2
def exitEnd (θ d : ℝ) : ℝ := d / (sqrt 2 * sqrt θ)

def exitDisplacement (m : ℕ) (M r d : ℝ) (k : ℕ) : ℝ :=
  let u := ((m:ℝ)+1) / M
  let v := exitSlope u r * ((min k m : ℕ) : ℝ) / ((m:ℝ)+1)
  if k = m+1 then max v (exitEnd u d) else v

def exitOffset (a θ r d : ℝ) {p : ℕ} (i : Fin (p+1)) : ℝ :=
  let v := exitSlope θ r * ordinaryExitPoint a i
  if i = Fin.last p then max v (exitEnd θ d) else v

theorem exit_displacement_formula (m : ℕ) {M : ℝ} (mp : 0 < M) (r d : ℝ) (k : ℕ) :
    let b := lateDisplacement m M (slopeThreshold M r) k
    exitDisplacement m M r d k =
      if k = m+1 then max b (d * sqrt M / (sqrt 2 * sqrt ((m:ℝ)+1))) else b := by
  intro b
  let n := (m:ℝ)+1
  have np : 0 < n := by unfold n; positivity
  have h : exitSlope (n/M) r * ((min k m : ℕ) : ℝ) / n = b := by
    change _ = (r * sqrt M * ((min k m : ℕ) : ℝ) / M) / (sqrt 2 * sqrt n)
    rw [exitSlope, Real.sqrt_div np.le]
    field_simp
    rw [sq_sqrt np.le, sq_sqrt mp.le]
    ring
  have e : exitEnd (n/M) d = d * sqrt M / (sqrt 2 * sqrt n) := by
    rw [exitEnd, Real.sqrt_div np.le]
    field_simp
  unfold exitDisplacement
  dsimp only
  rw [h,e]

theorem tilted_exit_iff {a M : ℝ} (mp : 0 < M) {m : ℕ}
    (inside : a * ((m:ℝ)+1) ≤ m) (r d : ℝ) (v : ArrayPair m) :
    v.swap ∈ tiltedExit a M r d m ↔
      ∀ k ∈ ordinaryLateRanks a m, 0 ≤
        -lowGap M v k / (sqrt 2 * sqrt ((m:ℝ)+1)) - exitDisplacement m M r d k := by
  have pos : 0 < sqrt 2 * sqrt ((m:ℝ)+1) := by positivity
  have mark : d ≤ rdgap m v.swap / (M * sqrt M) ↔
      d * sqrt M / (sqrt 2 * sqrt ((m:ℝ)+1)) ≤
        -lowGap M v (m+1) / (sqrt 2 * sqrt ((m:ℝ)+1)) := by
    have H : -lowGap M v (m+1) = rdgap (m+1) v.swap / M := by
      simp only [lowGap,rdgap,Prod.fst_swap,Prod.snd_swap,← neg_div,neg_sub]
    rw [H,last_true_gap,div_le_div_iff_of_pos_right pos,← div_div,
      le_div_iff₀ (sqrt_pos.mpr mp)]
  simp only [tiltedExit,mem_inter_iff,ordinary_late_integer_iff mp inside,mem_ofPred_eq,
    sub_nonneg,exit_displacement_formula _ mp]
  constructor
  · rintro ⟨cuts, h⟩ k hk
    split
    · subst k
      exact max_le (cuts _ hk) (mark.mp h)
    · exact cuts _ hk
  · intro test
    constructor
    · intro k hk
      specialize test k hk
      split at test
      · exact (le_max_left _ _).trans test
      · exact test
    · apply mark.mpr
      specialize test (m+1) (ordinary_late_rank_iff.mpr ⟨inside.trans (by simp), le_rfl⟩)
      rw [ite_eq_left rfl] at test
      exact (le_max_right _ _).trans test

theorem exit_rank_last {a : ℝ} (au : a ≤ 1) {p : ℕ} (pp : 0 < p) (m : ℕ) :
    ordinaryExitRank a (Fin.last p) m = m+1 := by
  rw [ordinaryExitRank,ordinaryExitPoint,Fin.val_last,div_self (by exact_mod_cast pp.ne' : (p:ℝ) ≠ 0),
    max_eq_right au,one_mul]
  exact_mod_cast Nat.ceil_natCast (m+1)

theorem exit_heat_limit {m : ℕ → ℕ} {M : ℕ → ℝ} {θ : ℝ}
    (ml : Tendsto m atTop atTop) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) :
    Tendsto (fun n => ((m n:ℝ)+1) / M n) atTop (𝓝 θ) := by
  have mt := tendsto_atTop_mono' atTop cap (tendsto_natCast_atTop_atTop.comp ml)
  have low : Tendsto (fun n => 1 / M n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop mt
  simpa only [add_div,add_zero] using heat.add low

theorem exit_offset_converges {m : ℕ → ℕ} {M : ℕ → ℝ} {a θ : ℝ} (ap : 0 < a) (au : a < 1)
    (ml : Tendsto m atTop atTop) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    (r d : ℝ) {p : ℕ} (pp : 0 < p) (i : Fin (p+1)) :
    Tendsto (fun n => exitDisplacement (m n) (M n) r d (ordinaryExitRank a i (m n))) atTop
      (𝓝 (exitOffset a θ r d i)) := by
  have U := exit_heat_limit ml cap heat
  have slope := (U.sqrt.const_mul r).div_const (sqrt 2)
  have T := ordinary_exit_rank_limit ap i ml
  let q := fun n => ((m n : ℝ)+1) / M n
  let k := fun n => ordinaryExitRank a i (m n)
  by_cases last : i = Fin.last p
  · subst i
    have E := tendsto_const_nhds.div (U.sqrt.const_mul (sqrt 2))
      (show sqrt 2 * sqrt θ ≠ 0 by positivity) (a := d)
    have H : Tendsto (fun n => (m n:ℝ)/((m n:ℝ)+1)) atTop (𝓝 (1:ℝ)) := by
      have W : Tendsto (fun n => 1/((m n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp ml
      have Z := W.const_sub 1
      rw [sub_zero] at Z
      apply Z.congr
      intro n
      field_simp
      ring
    simp only [exitOffset,exitDisplacement,exitSlope,exitEnd,exit_rank_last au.le pp,ordinaryExitPoint,
      Fin.val_last, div_self (by exact_mod_cast pp.ne' : (p:ℝ) ≠ 0), max_eq_right au.le,ite_true,
      min_eq_right (Nat.le_succ _),mul_div_assoc]
    simpa only [mul_div_assoc, Pi.div_apply] using (slope.mul H).max E
  have ip : i.val < p := by
    have h : i.val ≠ p := fun h => last (Fin.ext h)
    omega
  have small : ordinaryExitPoint a i < 1 :=
    max_lt au ((div_lt_one (by exact_mod_cast pp : 0 < (p:ℝ))).mpr (by exact_mod_cast ip))
  rw [exitOffset,ite_eq_right last]
  apply (slope.mul T).congr'
  filter_upwards [T.eventually (gt_mem_nhds small)] with n near
  have lo : k n < m n + 1 := by
    exact_mod_cast ((div_lt_one (by positivity : 0 < (m n:ℝ)+1)).mp near)
  change exitSlope (q n) r * ((k n:ℝ)/_) = exitDisplacement (m n) (M n) r d (k n)
  simp only [exitDisplacement,ite_eq_right lo.ne,min_eq_left (Nat.lt_succ_iff.mp lo),q,mul_div_assoc]

#print axioms tilted_exit_iff
#print axioms exit_offset_converges
end KiwiLean.R007.Gaussian

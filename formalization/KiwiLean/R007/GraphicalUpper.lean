import KiwiLean.R007.SparseCuts

/-! # A stretched-log upper bound for graphical and conjugate probabilities -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Filter Real SideCLT

private theorem scale_budget {n m : ℕ} (hn : 0 < n) (ha : continuumArea b ≤ √(n:ℝ))
    (hm : 0 < m) (hm' : (m:ℝ) ≤ √(log n)/10) :
    reach (4^m) m ≤ n.sqrt ∧
    ((2*reach (4^m) m+1+(reach (4^m) m+1)*4^m:ℕ):ℝ) ≤ temperature n := by
  let L : ℕ := 2*reach (4^m) m+1+(reach (4^m) m+1)*4^m
  have hn' : 0 < (n:ℝ) := by positivity
  have hh : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  have he : (L:ℝ)^4 ≤ n := by
    have hu : (L:ℝ) ≤ (2:ℝ)^(20*m^2) := by exact_mod_cast sparse_budget hm
    apply (pow_le_pow_left₀ (by positivity) hu 4).trans
    rw [← pow_mul,← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul,
      ← Real.log_le_log_iff (by positivity) hn',Real.log_exp]
    push_cast
    have hb : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hc : (10*(m:ℝ))^2 ≤ log n :=
      (pow_le_pow_left₀ (by positivity) (show 10*(m:ℝ) ≤ √(log n) by linarith) 2).trans_eq (Real.sq_sqrt hh)
    nlinarith only [hc,sq_nonneg (m:ℝ),mul_le_mul_of_nonneg_left hb (sq_nonneg (m:ℝ))]
  have hf : (L:ℝ)^2 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact he)
  constructor
  · have hh' : (L:ℝ)^2 ≤ n := hf.trans (Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]⟩)
    have hh'' : L ≤ n.sqrt := Nat.le_sqrt'.mpr (by exact_mod_cast hh')
    unfold L at hh''
    omega
  · apply le_of_sq_le_sq _ (temperature_pos n).le
    apply le_of_mul_le_mul_right _ continuum_area_at_center_pos
    rw [temperature_size n hn]
    exact (mul_le_mul hf ha continuum_area_at_center_pos.le (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hn'.le)

theorem graphical_le_conjugate (n : ℕ) :
    (graphicalProbability n).toReal ≤ (conjugateProbability n).toReal := by
  by_cases hn : Even n
  · rw [graphical_fraction hn]
    exact conjugate_fraction _
  have he : {p : Nat.Partition n | IsGraphical (YoungDiagram.ofPartition p)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    change IsGraphical (YoungDiagram.ofPartition p) at hp
    rw [← encode_shape p,graphical_code_iff,
      show (encodePart p).area = n from (codesAtSize n p).property] at hp
    exact hn hp.1
  simp [graphicalProbability,he]

end KiwiLean.R007.Switch

namespace KiwiLean.R007
open Filter Real SideCLT Switch
open scoped Topology

theorem graphical_stretched_upper :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (conjugateProbability n).toReal ≤ A * exp (-c*√(log n)) ∧
      (graphicalProbability n).toReal ≤ A * exp (-c*√(log n)) := by
  obtain ⟨C,hc,h⟩ := partition_price
  let a := -log (23/24)
  have hp : 0 < a := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hs := sparseCost_nonneg hc
  refine ⟨a/10,(1+sparseCost C)*exp a,by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 100)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((continuumArea b)^2))]
    with n hn hn' h1 h2
  have hu : 100 ≤ log n := (Real.le_log_iff_exp_le (by positivity)).mpr h1
  let m := ⌊√(log n)/10⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (by
    have : 10 ≤ √(log n) := Real.le_sqrt_of_sq_le (by linarith)
    linarith)
  have hm' : (m:ℝ) ≤ √(log n)/10 := Nat.floor_le (by positivity)
  obtain ⟨hd,ht⟩ := scale_budget hn' (Real.le_sqrt_of_sq_le h2) hm hm'
  suffices hh : (conjugateProbability n).toReal ≤
      (1+sparseCost C)*exp a*exp (-(a/10)*√(log n)) from ⟨hh,(graphical_le_conjugate _).trans hh⟩
  apply (sparse_geometric hc hn m hd ht).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (23/24:ℝ)^m = exp ((m:ℝ)*(-a)) := by
    unfold a
    rw [neg_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<23/24)]
  rw [he,Real.exp_le_exp]
  have hv : √(log n)/10 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  nlinarith only [mul_le_mul_of_nonneg_left hv.le hp.le]

theorem graphical_vanishes :
    Tendsto (fun n => (conjugateProbability n).toReal) atTop (𝓝 0) ∧
    Tendsto (fun n => (graphicalProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨c,A,hc,_,h⟩ := graphical_stretched_upper
  have t : Tendsto (fun n : ℕ => A * exp (-c*√(log n))) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul A
  exact ⟨squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) (h.mono fun _ => And.left) t,
    squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) (h.mono fun _ => And.right) t⟩

#print axioms graphical_stretched_upper
#print axioms graphical_vanishes
end KiwiLean.R007

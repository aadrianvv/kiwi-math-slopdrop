import KiwiLean.R033.ExteriorStationaryRatio
import KiwiLean.R033.NegativeCompactSech

/-! A stationary one-sided barrier and its uniform multiplicative price.
The estimate has no fixed loss at zero displacement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def stationaryExteriorPrice (G : PathLaw stationary) (l : ℝ) (g : ℝ → ℝ) :=
  G.μ.real (below G.X (Icc l 0) g)

theorem stationaryExteriorPrice_zero (G : PathLaw stationary) {l : ℝ} (ln : l ≤ 0) :
    stationaryExteriorPrice G l 0 = survival G.samples G.μ (-l) := by
  rw [←sech_shift G l (neg_nonneg.mpr ln),add_neg_cancel]
  rfl

theorem PathLaw.below_price_unique {K : ℝ → ℝ → ℝ} (P Q : PathLaw K) (S : Set ℝ)
    (g : ℝ → ℝ) : P.μ.real (below P.X S g) = Q.μ.real (below Q.X S g) := by
  let E := {w : C(ℝ,ℝ) | ∀ t ∈ S, w t ≤ g t}
  have me : MeasurableSet E := by
    apply IsClosed.measurableSet
    simp only [E,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have eq := congrArg (fun μ : Measure C(ℝ,ℝ) => μ E) (P.path_law_unique Q)
  simp only [Measure.map_apply P.path_meas me,Measure.map_apply Q.path_meas me] at eq
  exact congrArg ENNReal.toReal eq

theorem stationary_exterior_ratio_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : PathLaw stationary) {l : ℝ}, l ≤ reverseClock 0 1 →
      ∀ {D : ℝ}, 0 ≤ D → ∀ g : ℝ → ℝ, Continuous g →
      (∀ t, t ≤ 0 → g t ≤ exteriorCap D t) →
      stationaryExteriorPrice G l g ≤ exp (C*D)*stationaryExteriorPrice G l 0 := by
  obtain ⟨Q⟩ := path_exists continuous_stationary_reference
  obtain ⟨p,hp,W⟩ := negative_compact_countable Q zero_le_one zero_le_one
  let d := -log (min p 1)
  have d0 : 0 ≤ d := neg_nonneg.mpr (log_nonpos (lt_min hp zero_lt_one).le (min_le_right ..))
  let r := exp (-(1/2:ℝ))
  have rp : 0 < r := exp_pos _
  have ru : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  let a := fun j : ℕ => r^j
  have sa : Summable a := summable_geometric_of_lt_one rp.le ru
  have an (j : ℕ) : 0 ≤ a j := pow_nonneg rp.le _
  refine ⟨d*(∑' j, a j),mul_nonneg d0 (tsum_nonneg an),?_⟩
  intro G l wide D dp g _ band
  unfold stationaryExteriorPrice
  rw [G.below_price_unique Q _ g,G.below_price_unique Q _ 0]
  let S := Icc l 0
  let : Nonempty S := (nonempty_Icc.mpr (reverseWindow_lt wide).le).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq S
  let t (i : ℕ) := (z i : ℝ)
  let zone (i : ℕ) := distanceZone (t i) 0
  let n := cutoffZone (exp l) (exp 0) 0
  have bd (i) : zone i < n := zone_below_cutoff (exp_pos _) (exp_pos _)
    (exp_le_exp.mpr (z i).2.1) (exp_le_exp.mpr (z i).2.2) _
  let e := fun j => D*a j
  have en (j) : 0 ≤ e j := mul_nonneg dp (an j)
  have mass (j : ℕ) : min p 1 ≤ Q.μ.real {w | ∀ i : {i // zone i=j}, Q.X (t i) w ≤ -1} :=
    (min_le_left ..).trans (W (0-j-1) _ (fun i => (zone_interval i.property).1 (z i.val).2.2))
  have cov (x y) : 0 ≤ cov[Q.X x,Q.X y;Q.μ] := by
    rw [Q.covar]; exact (inv_pos.mpr (cosh_pos _)).le
  have H := KiwiLean.R007.Gaussian.finite_block_comparison Q.gaussian Q.meas Q.mean cov
    t 0 zone e n (fun _ _ => le_rfl) (fun j _ => en j)
    (lt_min hp zero_lt_one) (min_le_right ..) (fun j _ => mass j)
  simp only [ite_eq_left (bd _),Pi.zero_apply,zero_add] at H
  have eq : below Q.X S 0 = {w | ∀ i, Q.X (t i) w ≤ 0} := by
    ext w
    constructor
    · exact fun h i => h _ (z i).2
    intro h x hx
    exact hz.induction_on (p:=fun v => Q.X v w ≤ 0) ⟨x,hx⟩
      (isClosed_le ((Q.cont w).comp continuous_subtype_val) continuous_const) h
  rw [eq]
  have sub : below Q.X S g ⊆ {w | ∀ i, Q.X (t i) w ≤ e (zone i)} := by
    intro w hw i
    have low : t i ≤ 0 := (z i).2.2
    have b := zone_wall_upper (by norm_num : (0:ℝ) ≤ 1/2) 0 (t i)
    rw [sub_zero,abs_of_nonpos low,show -(1/2:ℝ)* -t i=t i/2 by ring] at b
    exact (hw _ (z i).2).trans ((band _ low).trans (mul_le_mul_of_nonneg_left b dp))
  apply ((measureReal_mono sub).trans H).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  apply exp_le_exp.mpr
  rw [mul_right_comm, mul_assoc,←tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun j (_:j∈Finset.range n) =>
    min_le_left (e j) 1)).trans ((sa.mul_left D).sum_le_tsum _ (fun j _ => en j))) d0

#print axioms stationary_exterior_ratio_upper
end KiwiLean.R033

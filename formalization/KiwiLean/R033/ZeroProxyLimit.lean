import KiwiLean.R033.ZeroProxyCompare

/-! Compact decisions sandwich the conditional price of the zero wall,
with an error independent of degree once the initial cut fits. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem zero_proxy_bounds {X : Type} [MeasurableSpace X] (V : Measure X) [IsProbabilityMeasure V]
    {A Z C E B : Set X} (ma : MeasurableSet A) (sub : Z ⊆ A)
    {ε : ℝ} (ep : 0 < ε) (cap : V.real C ≤ (1+ε/3) * V.real Z)
    (low : Z ⊆ E ∪ B) (high : A ∩ E ⊆ C ∪ B)
    (small : (ProbabilityTheory.cond V A).real B ≤ ε/3) :
    let q := (ProbabilityTheory.cond V A).real E + ε/3
    V.real Z / V.real A ≤ q ∧ q ≤ V.real Z / V.real A + ε := by
  intro q
  let Q := ProbabilityTheory.cond V A
  have eq (S : Set X) : Q.real S = V.real (A ∩ S) / V.real A := by
    unfold Q
    simp only [Measure.real,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
    ring
  have z : Q.real Z = V.real Z / V.real A := by rw [eq,inter_eq_right.mpr sub]
  have pay : Q.real C ≤ (1+ε/3) * Q.real Z := by
    rw [eq,z,←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((measureReal_mono inter_subset_right).trans cap)
      measureReal_nonneg
  have e : Q.real E = Q.real (A ∩ E) := by rw [eq,eq,←inter_assoc,inter_self]
  have u : Q.real E ≤ Q.real C + Q.real B :=
    e.trans_le ((measureReal_mono high).trans (measureReal_union_le ..))
  have b : Q.real B ≤ ε/3 := small
  have top : Q.real Z ≤ 1 := measureReal_le_one
  change _ ≤ Q.real E + ε/3 ∧ Q.real E + ε/3 ≤ _
  rw [←z]
  refine ⟨((measureReal_mono low).trans (measureReal_union_le ..)).trans
    (add_le_add le_rfl b),?_⟩
  linarith only [u,pay,b,mul_le_mul_of_nonneg_left top ep.le]

theorem symmetric_zero_subset (F : FBM.{0} (1/2)) (h : ℕ) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    symmetricFourEvent F h 0 η ⊆ symmetricFourEvent F h L η := by
  intro z hz i t ht
  exact (hz i t ht).trans (mul_le_mul_of_nonneg_right lp (exp_pos _).le)

theorem zero_ratio_limit (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (d4 : ∀ n, 4 ≤ d n)
    {L η : ℝ} (lp : 0 ≤ L) (hp : 0 < η) (initial : InitialMarkLimits F W d L η) :
    let V := Measure.pi fun _ : Fin 3 => W
    let h := terminalCut ∘ d
    ∃ c : ℝ, Tendsto (fun n => V.real (symmetricFourEvent F (h n) 0 η) /
      V.real (symmetricFourEvent F (h n) L η)) atTop (𝓝 c) := by
  intro V h
  apply limit_by_outer_bounds
  intro ε ep
  have small : 0 < ε/3 := by positivity
  obtain ⟨J,δ,jp,bp,decay,shell⟩ := zero_shell_price F W ind noise lp hp small
  obtain ⟨D,dp,cut⟩ := zero_cut_price F W ind noise lp η small
  obtain ⟨k,loc,gap⟩ := zero_cut_exists (J:=J) dp (half_pos bp)
  obtain ⟨b,lim⟩ := zero_proxy_limit F W ind noise big d4 lp jp initial
    (zeroInitial_mark F k jp (δ/2))
  refine ⟨_,_,lim.add_const (ε/3),?_⟩
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  filter_upwards [grow.eventually_ge_atTop (firstDyadSite k),grow.eventually_ge_atTop 2]
    with n size wh
  obtain ⟨low,high⟩ := zero_proxy_compare F size dp loc gap lp hp bp decay
  exact zero_proxy_bounds V (symmetricFour_meas ..) (symmetric_zero_subset F (h n) lp η)
    ep (shell wh) low high (cut wh k)

#print axioms zero_ratio_limit
end KiwiLean.R033

import KiwiLean.S0005.AxisHeatPair
import KiwiLean.S0005.AxisGenerator
import KiwiLean.S0005.Variation

/-! S0005. Euclidean Brownian motion satisfies the weak compensation
identities of the scalar reconstruction argument. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {d : ℕ} {e : Space d} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → Space d}

private theorem heat_step (p : Heat e) (i : Mode) (z : Space d) {s : ℝ} (hs : s < 1) :
    kernel (val e i.up) s 1 z - val e i.up z =
      ∫ t in Icc s 1, kernel (drift e i) s t z := by
  unfold kernel
  rw [p.equation i z (sub_pos.mpr hs),integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.le),
    ← intervalIntegral.integral_of_le hs.le]
  have he := intervalIntegral.integral_comp_sub_right (a:=s) (b:=1)
    (fun u => ∫ v, drift e i (z + Real.sqrt u • v) ∂stdGaussian (Space d)) s
  rw [sub_self] at he
  exact he.symm

private theorem D_eq (h : Brownian μ W) (p : Heat e) (i : Mode) {s : ℝ} (hs : s ≤ 1) :
    ∀ᵐ ω ∂μ, (obs e W s).D d i ω = ∫ t in Icc (0:ℝ) s, drift e i (W t ω) := by
  have H (l : Test) : ∀ᵐ ω ∂μ, Expect (volume.restrict (Icc (0:ℝ) s))
      (fun t => value e l i (W t ω)) ((obs e W s).occ l i ω) := by
    filter_upwards [((h.value_joint p l i).integrable (by norm_num)).prod_left_ae] with ω hω
    exact ⟨hω.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hs) le_rfl),
      (obs_occ ..).symm⟩
  filter_upwards [H .one,H .axis,H .belt] with ω u v w
  simp only [value_one] at u
  exact (u.lap v w d i).eq.symm

private theorem D_mem (h : Brownian μ W) (p : Heat e) (i : Mode) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : MemLp ((obs e W s).D d i) 2 μ := by
  have H (l : Test) : MemLp ((obs e W s).occ l i) 2 μ :=
    (h.occ_mem p l i hs).mono_exponent (by norm_num)
  unfold Data.D lap
  simp only [div_eq_mul_inv]
  exact ((((H .one).const_mul _).sub ((H .axis).const_mul _)).sub
    ((H .belt).const_mul _)).mul_const _

private theorem pure_mem (h : Brownian μ W) (p : Heat e) (i : Mode) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : MemLp (fun ω => val e i (W s ω)) 2 μ := by
  have he := h.val_mem p .one i hs
  simp only [value_one] at he
  exact he.mono_exponent (by norm_num)

private theorem D_pair (h : Brownian μ W) (p : Heat e) (i : Mode) (l : Test) (a : Mode)
    (I : List Factor) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ ω, ((obs e W 1).D d i ω - (obs e W s).D d i ω) * (obs e W s).raw l a I ω ∂μ) =
      ∫ ω, (∫ t in Icc s 1, kernel (drift e i) s t (W s ω)) * (obs e W s).raw l a I ω ∂μ := by
  rw [← h.drift_pair p i l a I hs]
  apply integral_congr_ae
  filter_upwards [D_eq h p i le_rfl,D_eq h p i hs.2,
    ((h.drift_joint p i).integrable (by norm_num)).prod_left_ae] with ω h1 h2 hω
  rw [h1,h2,←split_time (g:=fun t => drift e i (W t ω)) hω hs,add_sub_cancel_left]

omit [IsProbabilityMeasure μ] in
private theorem sub_pair {X Y R : Ω → ℂ} (hx : Integrable (fun ω => X ω * R ω) μ)
    (hy : Integrable (fun ω => Y ω * R ω) μ) :
    (∫ ω, (X ω - Y ω) * R ω ∂μ) = (∫ ω, X ω * R ω ∂μ) - ∫ ω, Y ω * R ω ∂μ := by
  simp_rw [sub_mul]
  exact integral_sub hx hy

private theorem B_pair (h : Brownian μ W) (p : Heat e) (i : Mode) {R : Ω → ℂ}
    (hr : MemLp R 2 μ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ ω, (obs e W s).B d i ω * R ω ∂μ) =
      (∫ ω, val e i.up (W s ω) * R ω ∂μ) - ∫ ω, (obs e W s).D d i ω * R ω ∂μ := by
  simp_rw [Data.B,←Data.endpoint_one,obs_endpoint,value_one]
  exact sub_pair ((pure_mem h p i.up hs).integrable_mul hr) ((D_mem h p i hs).integrable_mul hr)

theorem Brownian.pair (h : Brownian μ W) (p : Heat e) (i : Mode) (l : Test) (a : Mode)
    (I : List Factor) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ ω, (obs e W 1).B d i ω * (obs e W s).raw l a I ω ∂μ) =
      ∫ ω, (obs e W s).B d i ω * (obs e W s).raw l a I ω ∂μ := by
  rcases hs.2.eq_or_lt with rfl | hs'
  · rfl
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hr := (h.scaled p).raw_mem l a I hs
  have hx := h.transfer e l a I hs.1 hs' le_rfl (val_meas e i.up)
    ((pure_mem h p i.up h1).integrable_mul hr)
  have he := sub_pair hx.1 ((pure_mem h p i.up hs).integrable_mul hr)
  simp_rw [heat_step p i _ hs'] at he
  rw [← D_pair h p i l a I hs,sub_pair ((D_mem h p i h1).integrable_mul hr)
    ((D_mem h p i hs).integrable_mul hr)] at he
  rw [B_pair h p i hr h1,B_pair h p i hr hs,hx.2.1]
  linear_combination -he

theorem Brownian.compensated (h : Brownian μ W) (p : Heat e) :
    Compensated μ (radius W) (direction e W) d where
  raw i l a I _ hs := h.pair p i l a I (Ioc_subset_Icc_self hs)
  mean i := by
    have H := h.pair p i .one Mode.unit [] (s:=0) ⟨le_rfl,zero_le_one⟩
    simp only [Data.raw,Jet.prod,List.map_nil,List.prod_nil,Data.endpoint_one,Data.A_unit,
      mul_one] at H
    refine H.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [h.start] with ω hw
    simp [Data.B,Data.D,Data.A,obs,Data.atTime,radius,hw,Mode.up,lap]

theorem Brownian.moments (h : Brownian μ W) (p : Heat e) :
    Moments μ (Data.path (radius W) (direction e W)) d :=
  (h.scaled p).moments (h.compensated p)

#print axioms Brownian.moments
end KiwiLean.S0005.Axis.Polar

import KiwiLean.R404.Dec23SignedMomentTransfer
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23PhysicalFourSixTogether
/-! Genuine physical signed-bias radius prices for ordinary clipped
moments and normalized finite crop errors. No uniform arm estimate
at nonzero bias is an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Pivotal PhysicalArm ArmMenger RectPivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem finite_crop_prices {c J:ℝ}(hc:0<c)(J0:0≤J)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (paper:CriticalPaperLimits centerDisk)(K:ℝ):
    ∃A B:ℝ,0≤A ∧ 0≤B ∧ ∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤J*R^(-(3/4:ℝ)) →
      radiusPrice p R K A ∧ R^armExponent*(siteLaw p).real (fullPlaneArm 0 ⌊R⌋₊)≤B:=by
  have band:∀ᶠ r:ℝ in atTop,c/2≤r^armExponent*diskProb r ∧ r^armExponent*diskProb r≤c+1:=by
    exact (disk.eventually (Ioo_mem_nhds (half_lt_self hc) (by linarith:c<c+1))).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have env:=critical_envelope_from_two_sided_order (half_pos hc) band
  obtain ⟨W,W1,raw⟩:=(physical_four_six_together paper (half_pos hc) band).1 J J0
  let T:=euclideanCutoffBoxScale K
  have T1:1≤T:=le_max_left _ _
  have tp:0<T:=zero_lt_one.trans_le T1
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_disk_limit_and_four hc disk env J0 W1 tp raw
  refine ⟨U,U*(2:ℝ)^armExponent,G.upper_pos.le, mul_nonneg G.upper_pos.le (Real.rpow_nonneg (by norm_num) _),?_⟩
  filter_upwards [G.laws,eventually_ge_atTop (2:ℝ)] with R law big p dose
  have rp:0<R:=by linarith
  have range:R≤T*R:=le_mul_of_one_le_left rp.le T1
  have prices:=(law p dose).2.2
  constructor
  · intro d dp bound
    rw [←origin_fullPlaneArm_eq_radius dp]
    exact (prices 0 d dp (by change (d:ℝ)≤T*R/2 at bound;linarith only [bound,mul_pos tp rp])).2
  let s:=⌊R⌋₊
  have lo:R/2≤(s:ℝ):=by
    have H:R<(s:ℝ)+1:=Nat.lt_floor_add_one _
    linarith only [H,big]
  have sp:0<(s:ℝ):=(half_pos rp).trans_le lo
  have h:=(prices 0 s (Nat.cast_pos.mp sp) ((Nat.floor_le rp.le).trans range)).2
  have d0:0≤armExponent:=by norm_num [armExponent]
  have rat:R/(s:ℝ)≤2:=(div_le_iff₀ sp).mpr (by linarith only [lo])
  calc R^armExponent*(siteLaw p).real (fullPlaneArm 0 s)≤R^armExponent*(U*(s:ℝ)^(-armExponent)):=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg rp.le _)
       _=U*(R/(s:ℝ))^armExponent:=by rw [Real.div_rpow rp.le sp.le,Real.rpow_neg sp.le];ring
       _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg rp.le sp.le) rat d0) G.upper_pos.le

#print axioms finite_crop_prices
end KiwiLean.R404.Triangular.RecordCross

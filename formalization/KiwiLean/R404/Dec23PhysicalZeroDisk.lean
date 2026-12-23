import KiwiLean.R404.Dec23PeriodicOrdinaryArmPrices
/-! Full physical zero-dose aperture for the one-arm DISK amplitude.
The parameter may move at any o(R^{-3/4}) rate. This uses the genuine
finite pivotal sum, rather than a total-variation bound over all R² sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Pivotal KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem physical_zero_disk_amplitude {ι:Type*}{l:Filter ι}
    {M D K c:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1)
    (small:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0)):
    Tendsto (fun n=>(R n)^armExponent*euclideanArmProb (p n) (R n)) l (𝓝 c):=by
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have pay:Tendsto (fun n=>B*(|(p n:ℝ)-(critical:ℝ)| *(R n)^(3/4:ℝ))) l (𝓝 0):=by
    simpa only [mul_zero] using small.const_mul B
  apply (disk.comp inf).congr_dist
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ pay
  filter_upwards [inf.eventually uniform,inf.eventually (eventually_ge_atTop (65536:ℝ)),small.eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1/4)),pay.eventually (Iio_mem_nhds zero_lt_one)] with n raw Rbig tiny prod
  let r:=R n
  let v:=p n
  have R1:1≤r:=by linarith only [Rbig]
  have Rp:0<r:=zero_lt_one.trans_le R1
  have growth:1≤r^(3/4:ℝ):=Real.one_le_rpow R1 (by norm_num)
  have pert:|(v:ℝ)-(critical:ℝ)| *r^(3/4:ℝ)≤1/4:=tiny.le
  have four (u:Icc (0:ℝ) 1)(near:|(u:ℝ)-(critical:ℝ)|≤|(v:ℝ)-(critical:ℝ)|):FourPower u r K:=by
    apply raw
    rw [one_mul,Real.rpow_neg Rp.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos Rp _)]
    exact (mul_le_mul_of_nonneg_right near (Real.rpow_nonneg Rp.le _)).trans (pert.trans (by norm_num))
  have ready:FourReady v r K M D:=by
    refine ⟨(le_mul_of_one_le_right (abs_nonneg _) growth).trans pert,?_,fun u hu=>four u (closer ⟨hu.1.le,hu.2.le⟩)⟩
    change |(v:ℝ)-(critical:ℝ)| * (B*r^(3/4:ℝ))≤1
    calc _=B*(|(v:ℝ)-(critical:ℝ)| *r^(3/4:ℝ)):=by ring
         _≤1:=prod.le
  have E:=ready.scaled_disk_error env K1 (q:=v) le_rfl Rbig le_rfl
  rw [dist_comm]
  change dist (r^armExponent*euclideanArmProb v r) (r^armExponent*diskProb r)≤_
  rw [Real.dist_eq]
  exact E.trans_eq (by ring)

theorem physical_zero_scaled_disk_aperture {ι:Type*}{l:Filter ι}
    {M D K c:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1)
    (small:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0)){a:ℝ}(ap:0<a):
    Tendsto (fun n=>(R n)^armExponent*euclideanArmProb (p n) (a*R n)) l (𝓝 (a^(-armExponent)*c)):=by
  have scaled:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (a*R n)^(3/4:ℝ)) l (𝓝 0):=by
    have H:=small.mul_const (a^(3/4:ℝ))
    rw [zero_mul] at H
    refine H.congr' ?_
    filter_upwards [inf.eventually (eventually_ge_atTop (0:ℝ))] with n rp
    rw [Real.mul_rpow ap.le rp];ring
  have H:=(physical_zero_disk_amplitude env K1 uniform disk (inf.const_mul_atTop ap) p scaled).const_mul (a^(-armExponent))
  refine H.congr' ?_
  filter_upwards [inf.eventually (eventually_ge_atTop (0:ℝ))] with n rp
  change a^(-armExponent)*((a*R n)^armExponent*euclideanArmProb (p n) (a*R n))=_
  rw [Real.rpow_neg ap.le,Real.mul_rpow ap.le rp]
  field_simp [(Real.rpow_pos_of_pos ap armExponent).ne']

#print axioms physical_zero_disk_amplitude
#print axioms physical_zero_scaled_disk_aperture
end KiwiLean.R404.Triangular.RecordCross

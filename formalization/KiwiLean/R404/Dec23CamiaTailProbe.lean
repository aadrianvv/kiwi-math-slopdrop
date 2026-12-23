import KiwiLean.R404.Dec23PhysicalMassBands
import KiwiLean.R404.Dec23FinitePhysicalTail
import KiwiLean.R404.Dec23VolumeRadius

/-! Soft one-sided tail probes need no boundary regularity of a limiting
cluster area. The actual finite Bernoulli lattice controls their error
uniformly using the already verified critical pointwise upper. No infinite
cluster contributes: its ENat.toNat is zero and the probe vanishes there. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology Classical

def tailProbe (h:ℕ) (u:ℝ):ℝ:=min 1 (max 0 ((h:ℝ)*(u-1)))

theorem continuous_tailProbe (h:ℕ):Continuous (tailProbe h):=continuous_const.min (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))

theorem tailProbe_bounds (h:ℕ) (u:ℝ):0≤tailProbe h u ∧ tailProbe h u≤1:=⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem tailProbe_zero {u:ℝ} (h:ℕ) (H:u≤1):tailProbe h u=0:=by
  rw [tailProbe,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr H)),min_eq_right (by norm_num)]

theorem tailProbe_one {u:ℝ} {h:ℕ} (H:1≤(h:ℝ)*(u-1)):tailProbe h u=1:=min_eq_left (H.trans (le_max_right _ _))

def scaledNativeCard (n:ℕ) (ω:Config):ℝ:=((clusterVolume ω).toNat:ℝ)/(n:ℝ)

theorem measurable_scaledNativeCard (n:ℕ):Measurable (scaledNativeCard n):=
  ((measurable_of_countable (fun z:ℕ∞=>(z.toNat:ℝ))).comp measurable_clusterVolume).div_const _

theorem camia_tail_probe_band (h n:ℕ) (hp:0<h)(np:0<n) (ω:Config):
    let E: Set Config:={ω|(n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤}
    let A:=volumeCardinalInterval n ⌈(n:ℝ)/(h:ℝ)⌉₊
    0≤E.indicator (fun _=>(1:ℝ)) ω-tailProbe h (scaledNativeCard n ω) ∧
      E.indicator (fun _=>(1:ℝ)) ω-tailProbe h (scaledNativeCard n ω)≤A.indicator (fun _=>(1:ℝ)) ω:=by
  intro E A
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr np
  have hh:0<(h:ℝ):=Nat.cast_pos.mpr hp
  by_cases inf:clusterVolume ω=⊤
  · have notE:ω∉E:=fun e=>e.2 inf
    have U:scaledNativeCard n ω=0:=by simp [scaledNativeCard,inf]
    rw [Set.indicator_of_notMem notE,U,tailProbe_zero h (by norm_num),sub_zero]
    exact ⟨le_rfl,Set.indicator_nonneg (fun _ _=>by norm_num) _⟩
  have finite:(((clusterVolume ω).toNat:ℕ):ℕ∞)=clusterVolume ω:=ENat.natCast_toNat inf
  let k:ℕ:=(clusterVolume ω).toNat
  have ek:clusterVolume ω=(k:ℕ∞):=finite.symm
  have lo:ω∈E ↔ n≤k:=by change ((n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤) ↔ _;rw [and_iff_left inf,ek];exact_mod_cast Iff.rfl
  have x:scaledNativeCard n ω=(k:ℝ)/(n:ℝ):=rfl
  by_cases yes:n≤k
  · rw [Set.indicator_of_mem (lo.mpr yes),x]
    refine ⟨sub_nonneg.mpr (tailProbe_bounds h _).2,?_⟩
    by_cases small:k<n+⌈(n:ℝ)/(h:ℝ)⌉₊
    · have win:ω∈A:=by change (n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω<_;rw [ek];exact ⟨by exact_mod_cast yes,by exact_mod_cast small⟩
      rw [Set.indicator_of_mem win];exact sub_le_self _ (tailProbe_bounds h _).1
    · have big:n+⌈(n:ℝ)/(h:ℝ)⌉₊≤k:=le_of_not_gt small
      have b:(n:ℝ)+⌈(n:ℝ)/(h:ℝ)⌉₊≤(k:ℝ):=by exact_mod_cast big
      have H:(n:ℝ)/(h:ℝ)≤(k:ℝ)-(n:ℝ):=by linarith only [b,Nat.le_ceil ((n:ℝ)/(h:ℝ))]
      have I:1≤(h:ℝ)*((k:ℝ)/(n:ℝ)-1):=by
        have J:=(div_le_iff₀ hh).mp H
        have E:(h:ℝ)*((k:ℝ)/(n:ℝ)-1)=((k:ℝ)-(n:ℝ))*(h:ℝ)/(n:ℝ):=by field_simp [nn.ne'];ring
        rw [E,le_div_iff₀ nn,one_mul]
        exact J
      rw [tailProbe_one I,sub_self];exact Set.indicator_nonneg (fun _ _=>by norm_num) _
  · rw [Set.indicator_of_notMem (mt lo.mp yes),x,tailProbe_zero h ((div_le_one nn).mpr (by exact_mod_cast (lt_of_not_ge yes).le)),sub_zero]
    exact ⟨le_rfl,Set.indicator_nonneg (fun _ _=>by norm_num) _⟩

theorem integrated_probe_error {c:ℝ} (hc:0<c) (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃B:ℝ,0≤B ∧ ∀h:ℕ,0<h→∀ᶠ n:ℕ in atTop,
      |(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n-
       (n:ℝ)^(5/91:ℝ)*(∫ω,tailProbe h (scaledNativeCard n ω) ∂siteLaw critical)|≤2*B/(h:ℝ):=by
  obtain ⟨B,hB,H⟩:=critical_mass_band_boundary_uniform hc lim
  refine ⟨B,hB,?_⟩
  intro h hp
  filter_upwards [H,eventually_ge_atTop h] with n H nh
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr (hp.trans_le nh)
  have hh:0<(h:ℝ):=Nat.cast_pos.mpr hp
  let L:=⌈(n:ℝ)/(h:ℝ)⌉₊
  let E:Set Config:={ω|(n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤}
  let A:=volumeCardinalInterval n L
  let μ:=siteLaw critical
  let f:=fun ω=>tailProbe h (scaledNativeCard n ω)
  have mE:MeasurableSet E:= (measurable_clusterVolume measurableSet_Ici).inter (measurable_clusterVolume (measurableSet_singleton (⊤:ℕ∞)).compl)
  have mA:MeasurableSet A:=(measurable_clusterVolume measurableSet_Ici).inter (measurable_clusterVolume measurableSet_Iio)
  have int:Integrable f μ:=(integrable_const 1).mono' ((continuous_tailProbe h).measurable.comp (measurable_scaledNativeCard n)).aestronglyMeasurable
    (ae_of_all _ fun ω=>by rw [Real.norm_of_nonneg (tailProbe_bounds h _).1];exact (tailProbe_bounds h _).2)
  let e:=E.indicator fun _=>(1:ℝ)
  let a:=A.indicator fun _=>(1:ℝ)
  have ie:Integrable e μ:=(integrable_const 1).indicator mE
  have ia:Integrable a μ:=(integrable_const 1).indicator mA
  have le:0≤(∫ω,e ω-f ω ∂μ) ∧ (∫ω,e ω-f ω ∂μ)≤∫ω,a ω ∂μ:=
    ⟨integral_nonneg (fun ω=>(camia_tail_probe_band h n hp (hp.trans_le nh) ω).1),
     integral_mono (ie.sub int) ia (fun ω=>(camia_tail_probe_band h n hp (hp.trans_le nh) ω).2)⟩
  change |(n:ℝ)^(5/91:ℝ)*μ.real E-(n:ℝ)^(5/91:ℝ)*(∫ω,f ω ∂μ)|≤2*B/(h:ℝ)
  have Ee:(∫ω,e ω ∂μ)=μ.real E:=integral_indicator_one mE
  have Aa:(∫ω,a ω ∂μ)=μ.real A:=integral_indicator_one mA
  rw [integral_sub ie int,Ee,Aa] at le
  rw [←mul_sub,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg nn.le _) le.1)]
  have Lb:(L:ℝ)≤2*(n:ℝ)/(h:ℝ):=by
    have b:=(Nat.ceil_lt_add_one (by positivity:0≤(n:ℝ)/(h:ℝ))).le
    have ge:1≤(n:ℝ)/(h:ℝ):=(one_le_div hh).mpr (by exact_mod_cast nh)
    dsimp only [L];linarith
  calc _ ≤ (n:ℝ)^(5/91:ℝ)*μ.real A:=mul_le_mul_of_nonneg_left le.2 (Real.rpow_nonneg nn.le _)
       _ ≤ B*((L:ℝ)/(n:ℝ)):=H n le_rfl L
       _ ≤ B*((2*(n:ℝ)/(h:ℝ))/(n:ℝ)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Lb nn.le) hB
       _ = _:=by field_simp [hh.ne',nn.ne'];ring

#print axioms integrated_probe_error
end KiwiLean.R404.Triangular.RecordCross
end

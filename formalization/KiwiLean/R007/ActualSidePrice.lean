import KiwiLean.R007.ActualSideTarget
import KiwiLean.R007.PhysicalIidWingLlt
import KiwiLean.R007.ActualAreaPrice
/-! Genuine scalar exact-size disintegration: for an observed even
Durfee side d=2N in its entire sqrt(M) window the probability of the
actual size n, multiplied by M^(3/2), tends to an explicit strictly
positive Gaussian tilt depending on the side. The two physical wings
are both included; this is not two individually prescribed charges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

theorem fiber_double_atom (q:Tilt) (n d:ℕ)(hf:d^2≤n):
    (pairLaw q d).real (sizeFiber n d)=
      (doubleChargeLaw (chargeLaw 1 (fun i:Fin d=>geomSuccess q i.val))).real {integerSurplus n d}:=by
  let μ:=wingLaw q d
  let F:=fun x:Fin d→ℕ=>arrayMass x
  let ν:=chargeLaw 1 (fun i:Fin d=>geomSuccess q i.val)
  have w:MeasurePreserving F μ ν:=by
    refine ⟨measurable_of_countable _,?_⟩
    change (blockLaw _).map F=(blockLaw _).map (blockCharge 1)
    congr 1;funext x;simp [F,arrayMass,blockCharge,Nat.add_comm]
  let g:=fun z:ℕ×ℕ=>z.1+z.2
  have mg:Measurable g:=by fun_prop
  have s:MeasurePreserving g (ν.prod ν) (doubleChargeLaw ν):=⟨mg,rfl⟩
  have joint:=s.comp (w.prod w)
  have ev:(g ∘ Prod.map F F) ⁻¹' ({integerSurplus n d}:Set ℕ)=sizeFiber n d:=by
    ext x;change arrayMass x.1+arrayMass x.2=n-d^2 ↔d^2+arrayMass x.1+arrayMass x.2=n
    omega
  rw [←joint.map_eq];simp only [measureReal_def];rw [Measure.map_apply joint.measurable (measurableSet_singleton _),ev]
  rfl

def conditionalPrice (u:ℝ):ℝ:=
  ((sqrt 2)⁻¹*(sqrt (2*Real.pi)*exp (-(((4*b)*u/sqrt (clock b))/sqrt 2)^2/2))/(2*Real.pi))/sqrt (clock b)
theorem conditionalPrice_pos (u:ℝ):0<conditionalPrice u:=by
  have p:=clock_positive (show 0<b by exact Real.log_pos (by norm_num))
  unfold conditionalPrice;positivity

theorem actual_even_side_price (N:ℕ→ℕ){u:ℝ}(hN:∀n,0<N n)
    (U:Tendsto (fun n=>loc (temperature n) (2*N n)) atTop (𝓝 u)):
    Tendsto (fun n=>(temperature n*sqrt (temperature n))*
      (pairLaw (boltzTilt (temperature n) (temperature_pos n)) (2*N n)).real (sizeFiber n (2*N n)))
      atTop (𝓝 (conditionalPrice u)):=by
  let M:=temperature
  let d:=fun n=>2*N n
  let p:=fun (n:ℕ)(i:Fin (2*N n))=>geomSuccess (boltzTilt (M n) (temperature_pos n)) i.val
  let s:=fun n=>originalWingSd (M n) (temperature_pos n) (N n)
  let A:=fun n=>(doubleChargeLaw (chargeLaw 1 (p n))).real {integerSurplus n (d n)}
  have bp:0<b:=Real.log_pos (by norm_num)
  have D:=macroscopic_side_of_loc M temperature_pos temperature_large d U
  have X:Tendsto (fun n=>(N n:ℝ)/M n) atTop (𝓝 (b/2)):=by
    apply (D.div_const 2).congr';filter_upwards with n
    change ((2*N n:ℕ):ℝ)/M n/2=(N n:ℝ)/M n
    push_cast;ring
  have Nlarge:Tendsto N atTop atTop:=by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (X.pos_mul_atTop (by positivity) temperature_large).congr'
    filter_upwards with n;change (N n:ℝ)/M n*M n=(N n:ℝ)
    exact div_mul_cancel₀ _ (temperature_pos n).ne'
  have bounds:∀ᶠ n in atTop,(1/b)*(N n:ℝ)≤M n ∧ M n≤(4/b)*(N n:ℝ) ∧ (d n:ℝ)≤(2*b)*M n:=by
    filter_upwards [X.eventually (lt_mem_nhds (show b/4<b/2 by linarith)),
      X.eventually (gt_mem_nhds (show b/2<b by linarith))] with n hl hu
    have H1:=(lt_div_iff₀ (temperature_pos n)).mp hl
    have H2:=(div_lt_iff₀ (temperature_pos n)).mp hu
    constructor
    · calc (1/b)*(N n:ℝ)=(N n:ℝ)/b:=by ring
           _≤M n:=(div_le_iff₀ bp).mpr (by linarith only [H2,mul_comm b (M n)])
    constructor
    · calc _≤(4*(N n:ℝ))/b:=(le_div_iff₀ bp).mpr (by nlinarith only [H1,mul_comm b (M n)])
           _=_:=by ring
    · change ((2*N n:ℕ):ℝ)≤_;push_cast;nlinarith only [H2]
  obtain ⟨J,hJ⟩:=eventually_atTop.mp bounds
  have drop:Tendsto (fun j:ℕ=>j+J) atTop atTop:=tendsto_atTop_mono (fun _=>Nat.le_add_right _ _) tendsto_id
  have off:=integer_side_center N hN U
  let ξ:=(4*b)*u/sqrt (clock b)
  have R:Tendsto (fun n=>s n*A n) atTop
     (𝓝 ((sqrt 2)⁻¹*(sqrt (2*Real.pi)*exp (-(ξ/sqrt 2)^2/2))/(2*Real.pi))):=by
    apply (tendsto_add_atTop_iff_nat J).mp
    have T:=iid_boltzmann_lattice_local_limit (fun j=>N (j+J)) (fun _=>0)
      (fun j=>integerSurplus (j+J) (d (j+J))) (fun j=>M (j+J)) (fun j=>temperature_pos (j+J))
      (fun j=>hN _) (Nlarge.comp drop) (u:=1/b) (v:=4/b) (B:=2*b) (ξ:=ξ)
      (by positivity) (by positivity) (by positivity)
      (fun j=>(hJ _ (by omega: J≤j+J)).1)
      (fun j=>(hJ _ (by omega: J≤j+J)).2.1)
      (fun j=>by simpa only [zero_add] using (hJ _ (by omega:J≤j+J)).2.2)
    simp only [Nat.zero_add] at T
    apply T
    exact off.comp drop
  have C:=positive_wing_scale M temperature_pos temperature_large N hN bp D
  have P:=R.div C.2 C.1.ne'
  apply P.congr'
  filter_upwards [actual_side_feasible d U,C.2.eventually (lt_mem_nhds C.1)] with n feas positive
  have S:s n≠0:=by
    intro z;change 0<s n/(M n*sqrt (M n)) at positive;rw [z,zero_div] at positive;exact lt_irrefl _ positive
  rw [fiber_double_atom _ _ _ feas]
  change s n*A n/(s n/(M n*sqrt (M n)))=M n*sqrt (M n)*A n
  calc _=(s n*(M n*sqrt (M n)*A n))/s n:=by rw [div_div_eq_mul_div];ring
       _=_:=mul_div_cancel_left₀ _ S

#print axioms actual_even_side_price
end KiwiLean.R007.SideCLT

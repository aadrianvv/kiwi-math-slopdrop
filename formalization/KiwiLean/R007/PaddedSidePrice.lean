import KiwiLean.R007.ActualSidePrice
import KiwiLean.R007.PaddedSideCenter
import KiwiLean.R007.PhysicalPaddedWingLlt
/-! Genuine scalar exact-size disintegration for all moving central
Durfee sides, without parity restrictions. One physical lattice cell
per wing, if present, is accounted for in the Fourier integral rather
than being rounded away in a local limit on a discrete fiber. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

theorem actual_padded_side_price (N r:ℕ→ℕ){u:ℝ}(hN:∀n,0<N n)(short:∀n,r n≤1)
    (U:Tendsto (fun n=>loc (temperature n) (2*N n+r n)) atTop (𝓝 u)):
    Tendsto (fun n=>(temperature n*sqrt (temperature n))*
      (pairLaw (boltzTilt (temperature n) (temperature_pos n)) (2*N n+r n)).real (sizeFiber n (2*N n+r n)))
      atTop (𝓝 (conditionalPrice u)):=by
  let M:=temperature
  let d:=fun n=>2*N n+r n
  let p:=fun (n:ℕ)(i:Fin (2*N n))=>geomSuccess (boltzTilt (M n) (temperature_pos n)) i.val
  let s:=fun n=>originalWingSd (M n) (temperature_pos n) (N n)
  let q:=fun n=>boltzTilt (M n) (temperature_pos n)
  let κ:=fun n=>doubleChargeLaw (packetLaw (q n) (2*N n) (r n))
  let A:=fun n=>(sumChargeLaw (doubleChargeLaw (chargeLaw 1 (p n))) (κ n)).real {integerSurplus n (d n)}
  have bp:0<b:=Real.log_pos (by norm_num)
  have D:=paired_side_forgetting_last M temperature_pos temperature_large N r short U
  have X:Tendsto (fun n=>(N n:ℝ)/M n) atTop (𝓝 (b/2)):=by
    apply (D.div_const 2).congr';filter_upwards with n
    push_cast;ring
  have Nlarge:Tendsto N atTop atTop:=by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (X.pos_mul_atTop (by positivity) temperature_large).congr'
    filter_upwards with n;change (N n:ℝ)/M n*M n=(N n:ℝ)
    exact div_mul_cancel₀ _ (temperature_pos n).ne'
  have bounds:∀ᶠ n in atTop,(1/b)*(N n:ℝ)≤M n ∧ M n≤(4/b)*(N n:ℝ) ∧ ((2*N n:ℕ):ℝ)≤(2*b)*M n:=by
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
    · push_cast;nlinarith only [H2]
  obtain ⟨J,hJ⟩:=eventually_atTop.mp bounds
  have drop:Tendsto (fun j:ℕ=>j+J) atTop atTop:=tendsto_atTop_mono (fun _=>Nat.le_add_right _ _) tendsto_id
  have off:=optional_cell_center N r hN short U
  let ξ:=(4*b)*u/sqrt (clock b)
  have R:Tendsto (fun n=>s n*A n) atTop
     (𝓝 ((sqrt 2)⁻¹*(sqrt (2*Real.pi)*exp (-(ξ/sqrt 2)^2/2))/(2*Real.pi))):=by
    apply (tendsto_add_atTop_iff_nat J).mp
    have T:=padded_boltzmann_lattice_local_limit (fun j=>κ (j+J)) (fun j=>N (j+J)) (fun _=>0)
      (fun j=>integerSurplus (j+J) (d (j+J))) (fun j=>M (j+J)) (fun j=>temperature_pos (j+J))
      (fun j=>hN _) (Nlarge.comp drop) (u:=1/b) (v:=4/b) (B:=2*b) (ξ:=ξ)
      (by positivity) (by positivity) (by positivity)
      (fun j=>(hJ _ (by omega: J≤j+J)).1)
      (fun j=>(hJ _ (by omega: J≤j+J)).2.1)
      (fun j=>by simpa only [zero_add] using (hJ _ (by omega:J≤j+J)).2.2)
    simp only [Nat.zero_add] at T
    apply T
    · exact fun j=>(leftover_mean_price (M (j+J)) (temperature_pos _) _ _ (short _)).1
    · exact off.1.comp drop
    · exact off.2.comp drop
  have C:=positive_wing_scale M temperature_pos temperature_large N hN bp D
  have P:=R.div C.2 C.1.ne'
  apply P.congr'
  filter_upwards [actual_side_feasible d U,C.2.eventually (lt_mem_nhds C.1)] with n feas positive
  have S:s n≠0:=by
    intro z;change 0<s n/(M n*sqrt (M n)) at positive;rw [z,zero_div] at positive;exact lt_irrefl _ positive
  have eq:(pairLaw (q n) (d n)).real (sizeFiber n (d n))=A n:=by
    rw [fiber_double_atom _ _ _ feas]
    simpa only [A,κ,p,d,q,packetLaw,Nat.zero_add] using
      (padded_double_atom (q n) 0 (2*N n) (r n) (integerSurplus n (d n)))
  rw [eq]
  change s n*A n/(s n/(M n*sqrt (M n)))=M n*sqrt (M n)*A n
  calc _=(s n*(M n*sqrt (M n)*A n))/s n:=by rw [div_div_eq_mul_div];ring
       _=_:=mul_div_cancel_left₀ _ S


theorem actual_side_price (d:ℕ→ℕ){u:ℝ}
    (U:Tendsto (fun n=>loc (temperature n) (d n)) atTop (𝓝 u)):
    Tendsto (fun n=>(temperature n*sqrt (temperature n))*
       (pairLaw (boltzTilt (temperature n) (temperature_pos n)) (d n)).real (sizeFiber n (d n)))
       atTop (𝓝 (conditionalPrice u)):=by
  let N:=fun n=>max 1 (d n/2)
  let r:=fun n=>d n%2
  have B:0<b:=Real.log_pos (by norm_num)
  have D:=macroscopic_side_of_loc temperature temperature_pos temperature_large d U
  have large:Tendsto d atTop atTop:=by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (D.pos_mul_atTop B temperature_large).congr'
    filter_upwards with n;exact div_mul_cancel₀ _ (temperature_pos n).ne'
  have ee:∀ᶠn in atTop,2*N n+r n=d n:=by
    filter_upwards [large.eventually_ge_atTop 2] with n hn
    dsimp only [N,r];rw [max_eq_right (by omega:1≤d n/2)];omega
  have PP (n):0<N n:=lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have L (n):r n≤1:=by dsimp only [r];omega
  have hp:Tendsto (fun n=>loc (temperature n) (2*N n+r n)) atTop (𝓝 u):=by
    apply U.congr';filter_upwards [ee] with n e;rw [e]
  apply (actual_padded_side_price N r PP L hp).congr'
  filter_upwards [ee] with n e;rw [e]
#print axioms actual_side_price
end KiwiLean.R007.SideCLT

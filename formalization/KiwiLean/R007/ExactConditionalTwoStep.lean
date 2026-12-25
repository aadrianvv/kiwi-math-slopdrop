import KiwiLean.R007.ExactPooledArea
import KiwiLean.R007.ExactPosteriorLattice

/-! The sign posterior's true integer atoms satisfy a two-step gradient
of order M⁻³, *relative* to the all-cuts probability, not an absolute
bound that deteriorates under rare conditioning. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set KiwiLean.R007.Switch.Low.Sharp
open scoped ENNReal NNReal Topology

theorem true_lattice_two_step :
    ∀ᶠ N:ℕ in atTop, ∀ {M:ℝ}(p:0<M){d:ℕ},2*N≤d→((2*N:ℕ):ℝ)≤M/2→∀j:ℕ,
    (N:ℝ)^3 * |(sizeGivenCutsLaw p d:Measure ℕ).real {j+2}-(sizeGivenCutsLaw p d:Measure ℕ).real {j}|≤smoothC:=by
  filter_upwards [tracked_area_gradient] with N hn
  intro M p d nd nm j
  let E:Set (Fin d→ℤ):={D|passes (fun _=>0) D}
  have HP:0<signPrice p d:=ENNReal.toReal_pos (all_signs_nonzero _ _) (measure_ne_top _ _)
  have hand (v:ArrayPair d):contrastRow v∈E ↔ v∈event d:=by rw [event_as_contrast];rfl
  have h:=hn p nd nm j E
  dsimp only at h
  rw [add_sub_add_right_eq_sub] at h
  have c:(contrastLaw (boltzTilt M p) d).real E=signPrice p d:=true_contrast_price _ _
  rw [c] at h
  simp_rw [hand] at h
  rw [size_posterior_atom,size_posterior_atom,←sub_div,abs_div,abs_of_pos HP,←mul_div_assoc,div_le_iff₀ HP]
  exact h

theorem macroscopic_posterior_gradient (M:ℕ→ℝ)(p:∀n,0<M n)(large:Tendsto M atTop atTop)
    {b:ℝ}(bp:0<b):
    ∃C:ℝ,0<C ∧ ∀ᶠ n in atTop, ∀ d:ℕ, b/2*M n < d → ∀ j:ℕ, (M n*sqrt (M n))^2 *
       |(sizeGivenCutsLaw (p n) d:Measure ℕ).real {j+2}-
        (sizeGivenCutsLaw (p n) d:Measure ℕ).real {j}|≤C:=by
  let η:=min (b/8) (1/8:ℝ)
  let N:=fun n=>⌊η*M n⌋₊
  let A:=2/η
  have ep:0<η:=lt_min (by positivity) (by norm_num)
  have ap:0<A:=div_pos (by norm_num) ep
  have Nt:Tendsto N atTop atTop:=tendsto_nat_floor_atTop.comp (large.const_mul_atTop ep)
  refine ⟨A^3*smoothC,mul_pos (pow_pos ap _) smooth_pos,?_⟩
  filter_upwards [Nt.eventually true_lattice_two_step,(large.const_mul_atTop ep).eventually_ge_atTop 2] with n grad big
  intro d side
  have P:=p n
  have top:(N n:ℝ)≤η*M n:=Nat.floor_le (mul_nonneg ep.le P.le)
  have bot:η*M n< (N n:ℝ)+1:=Nat.lt_floor_add_one _
  have fit:2*N n≤d:=by
    have H:η*M n≤(b/8)*M n:=mul_le_mul_of_nonneg_right (min_le_left ..) P.le
    have J: b/2*M n < d := side
    have U:2*(N n:ℝ)≤d:=by linarith only [top,H,J,Nat.cast_nonneg (α:=ℝ) (N n)]
    exact_mod_cast U
  have fitM:((2*N n:ℕ):ℝ)≤ M n/2:=by
    have H:η*M n≤(1/8)*M n:=mul_le_mul_of_nonneg_right (min_le_right ..) P.le
    push_cast;linarith only[top,H,P]
  have low:M n≤A*(N n:ℝ):=by
    change M n≤2/η*(N n:ℝ)
    rw [div_mul_eq_mul_div,le_div_iff₀ ep]
    change 2≤η*M n at big
    linarith only[big,bot,mul_comm (M n) η]
  intro j
  have sm:=grad (p n) fit fitM j
  rw [mul_pow,sq_sqrt P.le]
  have cn:(M n)^3 ≤ (A*(N n:ℝ))^3:=by gcongr
  rw [mul_pow] at cn
  have H:=mul_le_mul_of_nonneg_right cn (abs_nonneg ((sizeGivenCutsLaw (p n) d:Measure ℕ).real {j+2} -
    (sizeGivenCutsLaw (p n) d:Measure ℕ).real {j}))
  calc
    _ = (M n)^3 * _ := by ring
    _ ≤ _ := H
    _ = A^3*((N n:ℝ)^3*_) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sm (pow_nonneg ap.le _)

theorem posterior_scale_gradient (M:ℕ→ℝ)(d:ℕ→ℕ)(p:∀n,0<M n)(large:Tendsto M atTop atTop)
    {b:ℝ}(bp:0<b)(geom:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b)):
    ∃C:ℝ,0<C ∧ ∀ᶠ n in atTop, ∀ j:ℕ, (M n*sqrt (M n))^2 *
       |(sizeGivenCutsLaw (p n) (d n):Measure ℕ).real {j+2}-
        (sizeGivenCutsLaw (p n) (d n):Measure ℕ).real {j}|≤C:=by
  obtain ⟨C,cp,H⟩:=macroscopic_posterior_gradient M p large bp
  refine ⟨C,cp,?_⟩
  filter_upwards [H,geom.eventually_const_lt (show b/2<b by linarith)] with n hn lo
  exact hn (d n) ((lt_div_iff₀ (p n)).mp lo)

#print axioms posterior_scale_gradient
end KiwiLean.R007.BlockFourier.Temperature


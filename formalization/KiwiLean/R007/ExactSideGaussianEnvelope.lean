import KiwiLean.R007.DurfeeWeightedMixture
/-! Global Gaussian envelope for the original untruncated dequantized
Durfee side. Unlike mere weak or L¹ convergence, this permits all fixed
polynomial growth in a two-side pinned-kernel observable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem side_distance_envelope (q:Tilt)(d:ℕ):∃j:ℕ,|(d:ℝ)-(sideMode q:ℝ)|≤j ∧
   (sideLaw q).real {d}≤(sideLaw q).real {sideMode q}*(q:ℝ)^(j*(j-1)):=by
  let m:=sideMode q
  obtain ⟨j,J,H⟩:∃j:ℕ,|(d:ℝ)-(m:ℝ)|≤j ∧
      sideWeight q d≤sideWeight q m*(q:ℝ)^(j*(j-1)):=by
    rcases le_total m d with h|h
    · refine ⟨d-m,?_,?_⟩
      · rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      · convert upper_side_envelope q (d-m) using 1
        exact congrArg (sideWeight q) (by change d=m+(d-m);omega)
    · refine ⟨m-d,?_,?_⟩
      · rw [Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))];linarith
      · convert lower_side_envelope q (m-d) (Nat.sub_le m d) using 1
        exact congrArg (sideWeight q) (by change d=m-(m-d);omega)
  refine ⟨j,J,?_⟩
  rw [sideLaw_atom,sideLaw_atom]
  exact (div_le_div_of_nonneg_right H (KiwiLean.R007.normalizer_pos q).le).trans_eq (by ring)

theorem side_grid_envelope {M:ℝ}(mp:0<M)(big:1≤M)(x:ℝ):
    dequantized M mp x≤(sqrt M*(sideLaw (expTilt M mp)).real {sideMode (expTilt M mp)})*
         exp (2-x^2/8):=by
  let q:=expTilt M mp
  let m:=sideMode q
  let s:=sqrt M
  let d:=indexedSide M x
  have sp:0<s:=Real.sqrt_pos.mpr mp
  have sq:s^2=M:=Real.sq_sqrt mp.le
  by_cases outside:x+b*s∈Ici (0:ℝ)
  · have H0:0≤(x+b*s)*s:=mul_nonneg outside sp.le
    have H1:(d:ℝ)≤(x+b*s)*s:=Nat.floor_le H0
    have H2:(x+b*s)*s<(d:ℝ)+1:=Nat.lt_floor_add_one _
    have md:|(m:ℝ)-M*b|<1:=durfee_mode_location M mp
    obtain ⟨j,jd,H⟩:=side_distance_envelope q d
    have E:(x+b*s)*s=x*s+M*b:=by rw [←sq];ring
    rw [E] at H1 H2
    have Y:|x*s|≤(j:ℝ)+2:=by
      rcases abs_lt.mp md with ⟨i1,i2⟩
      change |(d:ℝ)-(m:ℝ)|≤_ at jd
      rcases abs_le.mp jd with ⟨j1,j2⟩
      exact abs_le.mpr ⟨by linarith only[H1,i1,j1],by linarith only[H2,i2,j2]⟩
    have Q: x^2*M≤((j:ℝ)+2)^2:=by
      rw [←sq,←mul_pow]
      simpa only[sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Y 2
    have N: (j:ℝ)*((j:ℝ)-1)≤((j*(j-1):ℕ):ℝ):=by
      cases j with
      | zero=>norm_num
      | succ j=>push_cast;ring_nf; rfl
    have B:(q:ℝ)^(j*(j-1))≤exp (2-x^2/8):=by
      rw [expTilt_pow,exp_le_exp,div_le_iff₀ mp]
      nlinarith only[Q,N,sq_nonneg ((j:ℝ)-1),(Nat.cast_nonneg j:0≤(j:ℝ)),big]
    unfold dequantized
    rw [indicator_of_mem outside]
    change s*(sideLaw q).real {d}≤(s*(sideLaw q).real {m})*_
    exact ((mul_le_mul_of_nonneg_left H sp.le).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B measureReal_nonneg) sp.le)).trans_eq (by ring)
  · unfold dequantized
    rw [indicator_of_notMem outside]
    positivity

theorem side_density_global_bound {M:ℕ→ℝ}(p:∀n,0<M n)(hi:Tendsto M atTop atTop):
    ∃C:ℝ,0<C ∧ ∀ᶠn in atTop,∀x:ℝ,dequantized (M n) (p n) x≤C*exp (-(1/8:ℝ)*x^2):=by
  let D:ℝ:=1/sqrt (Real.pi/2)+1
  have dp:0<D:=by dsimp[D];positivity
  refine ⟨D*exp 2,mul_pos dp (exp_pos _),?_⟩
  have B:∀ᶠn in atTop,sqrt (M n)*(sideLaw (expTilt (M n) (p n))).real {sideMode (expTilt (M n) (p n))}≤D:=
    ((durfee_modal_local_limit M p hi).eventually_lt_const (show 1/sqrt (Real.pi/2)<D by dsimp[D];linarith)).mono fun _ h=>h.le
  filter_upwards [B,hi.eventually_ge_atTop 1] with n hn h1 x
  apply (side_grid_envelope (p n) h1 x).trans
  apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq
  rw [show 2-x^2/8=2+(-(1/8:ℝ)*x^2) by ring,exp_add,mul_assoc]

#print axioms side_density_global_bound
end KiwiLean.R007.SideCLT

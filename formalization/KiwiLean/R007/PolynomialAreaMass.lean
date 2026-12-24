import KiwiLean.R007.ActualModalAtoms
import KiwiLean.R007.ActualAreaPrice
/-! Polynomial cost of the *joint* fixed-area conjugate-dominance
event under a genuine near-central tilt, for every sufficiently large
integer, not a subsequence. Only the single-event lower bound is
asserted, not either sharp survival exponent or prefactor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Filter Real BlockFourier
open scoped Topology

def liveTilt (n:ℕ):Tilt:=modeTilt (2*liveHalf n) (by have:=liveHalf_pos n;omega)
def baseMass (n:ℕ):ℝ:=(boltzLaw (liveTilt n)).real (atArea n ∩ {u|gapTests (fun _=>0) u})
def sizeConst:ℝ:=1+16*(1+2/Real.log 2)
def stdConst:ℝ:=1+2*(4/Real.log 2)^2
theorem sizeConst_pos:0<sizeConst:=by unfold sizeConst;positivity
theorem stdConst_pos:0<stdConst:=by unfold stdConst;positivity

theorem size_at_live (n:ℕ) : 1+(n:ℝ)≤sizeConst*(liveHalf n:ℝ)^2:=by
  let m:=liveHalf n
  have P:1≤m:=liveHalf_pos n
  have M:(1:ℝ)≤m:=by exact_mod_cast P
  have U:centralHalf n≤m:=le_max_right _ _
  have K:(↑(2*(centralHalf n+1):ℕ):ℝ)≤4*(m:ℝ):=by
    exact_mod_cast (show 2*(centralHalf n+1)≤4*m by omega)
  have L:=((central_bracket n).2.trans_le (modal_area_window _).2).le
  have L':(n:ℝ)≤(1+2/Real.log 2)*(4*(m:ℝ))^2:=L.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) K 2) (by positivity))
  change 1+(n:ℝ)≤(1+16*(1+2/Real.log 2))*(m:ℝ)^2
  have MM:(1:ℝ)≤(m:ℝ)^2:=by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) M 2
  nlinarith only [MM,L']

theorem std_at_live (m:ℕ) (hm:0<m):modalStd m hm ≤ stdConst*(m:ℝ)^2:=by
  let t:ℝ:=2*(4/Real.log 2)^2
  have T:0≤t:=by dsimp [t];positivity
  have M:1≤(m:ℝ):=by exact_mod_cast hm
  have M0:0≤(m:ℝ):=Nat.cast_nonneg _
  have V:modalVar m hm≤t*(m:ℝ):=(modal_variance_scale m hm).2.trans_eq (by dsimp [t];ring)
  have C:1≤(1+t)*(m:ℝ):=by nlinarith only [M,mul_nonneg T M0]
  have C0:0≤(1+t)*(m:ℝ):=by positivity
  have S:sqrt (modalVar m hm)≤(1+t)*(m:ℝ):=by
    apply Real.sqrt_le_iff.mpr ⟨C0,?_⟩
    have H:=mul_le_mul_of_nonneg_left C C0
    nlinarith only [H,M0,V]
  change (m:ℝ)*sqrt (modalVar m hm)≤(1+t)*(m:ℝ)^2
  exact (mul_le_mul_of_nonneg_left S M0).trans_eq (by ring)

/-- Elementary bookkeeping separated out so only the checked LLT
and the actual ballot pricing pay for the small conditioning event. -/
theorem polynomial_account {m n K L s p r G t:ℝ} (hm:1≤m) (ht:0≤t)
    (hp:0≤p) (_hr:0≤r) (hG:0≤G) (hK:0≤K)
    (side:1≤(7*m)*s) (a:t≤(K*m^2)*p) (b:t≤(K*m^2)*r)
    (charge:s*(p*r)≤(1+n)*G) (size:1+n≤L*m^2):
    t^2≤7*K^2*L*(m^7*G) := by
  have m0:0≤m:=by linarith
  have S0:0≤(7*m)*s:=(by norm_num : (0:ℝ)≤1).trans side
  have B:=mul_le_mul a b ht (mul_nonneg (mul_nonneg hK (sq_nonneg _)) hp)
  have D:1*(t*t)≤((7*m)*s)*(((K*m^2)*p)*((K*m^2)*r)):=mul_le_mul side B (mul_nonneg ht ht) S0
  calc t^2≤(7*K^2*m^5)*(s*(p*r)):=by nlinarith only [D]
       _≤(7*K^2*m^5)*((1+n)*G):=mul_le_mul_of_nonneg_left charge (by positivity)
       _≤(7*K^2*m^5)*((L*m^2)*G):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right size hG) (by positivity)
       _=_:=by ring

theorem actual_area_conjugate_poly :
    ∃c:ℝ,0<c ∧ ∀ᶠ n:ℕ in atTop,c≤(liveHalf n:ℝ)^7*baseMass n := by
  let t:=sqrt (2*Real.pi)/(2*Real.pi)/2
  have y:0<sqrt (2*Real.pi)/(2*Real.pi):=by positivity
  have t0:0<t:=by dsimp [t];positivity
  have Q:t<sqrt (2*Real.pi)/(2*Real.pi):=by dsimp [t];linarith
  let denom:=7*stdConst^2*sizeConst
  have denom0:0<denom:=by dsimp [denom];positivity [sizeConst_pos,stdConst_pos]
  refine ⟨t^2/denom,by positivity,?_⟩
  filter_upwards [actual_two_wing_limits.1.eventually (lt_mem_nhds Q),
    actual_two_wing_limits.2.eventually (lt_mem_nhds Q),centralHalf_tendsto.eventually_ge_atTop 1] with n hl hu hn
  let m:=liveHalf n;have hp:0<m:=liveHalf_pos n
  have m1:(1:ℝ)≤m:=by exact_mod_cast hp
  let ν:=chargeLaw 1 (modalSuccess m hp)
  let q:=liveTilt n
  let s:ℝ:=(sideLaw q).real {2*m}
  have T:=prescribed_side_mass (2*m) (by omega)
  have side:1≤(7*(m:ℝ))*s:=by
    change 1/(2*((2*m:ℕ):ℝ)+3)≤s at T
    have B:1≤s*(2*((2*m:ℕ):ℝ)+3):=(div_le_iff₀ (by positivity)).mp T
    push_cast at B
    have s0:0≤s:=measureReal_nonneg
    nlinarith only [B,mul_nonneg s0 (sub_nonneg.mpr m1)]
  have C:s*(ν.real {lowerCharge n}*ν.real {upperCharge n})≤(1+(n:ℝ))*baseMass n:=
    actual_area_good_price q n (2*m) _ _ (charges_at_mode n hn).1
  have P (z:ℕ) (h:t≤modalStd m hp*ν.real {z}):t≤(stdConst*(m:ℝ)^2)*ν.real {z}:=
    h.trans (mul_le_mul_of_nonneg_right (std_at_live m hp) measureReal_nonneg)
  apply (div_le_iff₀ denom0).mpr
  exact (polynomial_account m1 t0.le measureReal_nonneg measureReal_nonneg measureReal_nonneg
    stdConst_pos.le side (P _ hl.le) (P _ hu.le) C (size_at_live n)).trans_eq (by change 7*stdConst^2*sizeConst*((liveHalf n:ℝ)^7*baseMass n)=((liveHalf n:ℝ)^7*baseMass n)*denom;dsimp only [denom];ring)
#print axioms actual_area_conjugate_poly
end KiwiLean.R007.Switch

import KiwiLean.R404.Dec24ShapeLocalMass
import KiwiLean.R404.TriangularFisherActualEnvelope
import KiwiLean.R398.CrosscutSeparation
/-! Fixed-ratio all-components local mass, with a threshold proportional
to H^(91/48). The ordinary FISHER data need only hold at one scale, 20H. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set MeasureTheory RectangleCrossing
open scoped ENNReal Classical
private theorem enough_columns {q g η:ℝ} (_qp:0<q) (gp:0<g) (ηp:0<η) :
    ∃N:ℕ,∀j:ℕ,N≤j→4*q⁻¹*Real.exp (-(g*j))≤η:=by
  obtain ⟨N,hn⟩:=exists_nat_ge (((4*q⁻¹)/η)/g)
  refine ⟨N,fun j hj=>?_⟩
  have E:(4*q⁻¹)/η≤g*(j:ℝ):=by
    have H:((4*q⁻¹)/η)≤(j:ℝ)*g:=(div_le_iff₀ gp).mp (hn.trans (Nat.cast_le.mpr hj))
    linarith
  have e:4*q⁻¹≤Real.exp (g*j)*η:=(div_le_iff₀ ηp).mp (E.trans (by linarith only [Real.add_one_le_exp (g*(j:ℝ))]))
  rw [Real.exp_neg,←div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
theorem local_mass_at_fixed_radius {t₀:ℕ} (ht:20≤t₀)
    {K k cShield q a b c η:ℝ} (Kp:0≤K) (kp:0<k) (qp:0<q) (q1:q≤1)
    (ap:0<a) (bp:0<b) (cp:0<c) (ηp:0<η) :
    ∃d:ℝ,0<d ∧ ∃H₀:ℕ,∀H≥H₀,∀p:Set.Icc (0:ℝ) 1,
      FisherPublishedInputs (5*H) t₀ p K k cShield q a b c →
      (siteLaw p).real (annularLight (5*H) ⌈d*(H:ℝ)^volumeExponent⌉₊)≤η:=by
  have first:=coreFirstConstant_pos kp
  have second:=coreSecondConstant_pos K
  have g:0<attachmentRate*heavyChance a b c K k:=by
    unfold heavyChance;positivity [attachmentRate_pos]
  obtain ⟨N,small⟩:=enough_columns qp g ηp
  let M:ℕ:=480*(N+1)
  have mp:0<M:=by dsimp [M];omega
  let d:ℝ:=(coreFirstConstant k/2)*(1/(2*(M:ℝ)))^volumeExponent
  have dp:0<d:=by dsimp [d];positivity
  refine ⟨d,dp,t₀*M,?_⟩
  intro H hH p P
  let t:=H/M
  have t0:t₀≤t:=(Nat.le_div_iff_mul_le mp).mpr hH
  have tp:0<t:=by omega
  have tl:t*M≤H:=Nat.div_mul_le_self H M
  have large:480*t≤5*H:=by
    have l:480≤M:=by dsimp [M];omega
    exact (Nat.mul_le_mul_right t l).trans ((Nat.mul_comm M t).le.trans (tl.trans (by omega)))
  have hpos:0<H:=lt_of_lt_of_le (Nat.mul_pos (by omega:0<t₀) mp) hH
  have hs:0<5*H:=by omega
  let C:=spacedStripColumns tp large
  have Nle:N≤C.size:=by
    have N0:(N+1)*(480*t)≤H:=by rw [show (N+1)*(480*t)=t*M by dsimp [M];ring];exact tl
    have R:5*H≤C.size*(480*t):=C.lower_count
    have mul:N*(480*t)≤C.size*(480*t):=(Nat.mul_le_mul_right _ (Nat.le_succ N)).trans (N0.trans ((show H≤5*H by omega).trans R))
    exact Nat.le_of_mul_le_mul_right mul (by omega)
  have up (x:Site)(L:ℕ)(Lp:0<L)(Ls:L≤3*t):
      (siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius Lp]
    exact P.arm_upper L Lp (by omega)
  have low (x:Site): k*((3*t:ℕ):ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm x (3*t)):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius (by omega:0<3*t)]
    exact P.arm_lower _ (by omega) (by omega)
  have sides:CrosscutTwoSides (5*H):=fun r=>⟨(r.trace_subset_both_closures hs).1,
    (r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  have P0:=local_all_components_price hs (ht.trans t0) large C sides p P.bk ap.le bp.le cp.le Kp kp
    qp q1 P.blocker (P.strip t tp t0 large) up low
  have Hbig:H≤2*(t*M):=by
    have L:H<t*M+M:=Nat.lt_div_mul_add mp
    have l:=Nat.mul_le_mul_right M (show 1≤t by omega)
    omega
  have scal:(1/(2*(M:ℝ)))*(H:ℝ)≤t:=by
    have mpos:(0:ℝ)<M:=by exact_mod_cast mp
    have b:(H:ℝ)≤2*((t:ℝ)*(M:ℝ)):=by exact_mod_cast Hbig
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have threshold:⌈d*(H:ℝ)^volumeExponent⌉₊ ≤reservoirCoreThreshold k t:=by
    apply Nat.ceil_le_ceil
    dsimp [d]
    rw [mul_assoc,←Real.mul_rpow (by positivity) (Nat.cast_nonneg H)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) scal volumeExponent_pos.le) (by positivity)
  have sub:annularLight (5*H) ⌈d*(H:ℝ)^volumeExponent⌉₊⊆annularLight (5*H) (reservoirCoreThreshold k t):=by
    rintro ω ⟨x,hx,y,hy,w,z⟩
    exact ⟨x,hx,y,hy,w,z.trans_le threshold⟩
  exact (measureReal_mono sub).trans (P0.trans (small C.size Nle))
#print axioms local_mass_at_fixed_radius
end KiwiLean.R404.Triangular.Shape

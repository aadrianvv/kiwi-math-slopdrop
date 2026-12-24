import KiwiLean.R404.Dec24ShapeExactSmallRemainder
import KiwiLean.R404.Dec24ShellInputCore

/-! Compact-volume uniformity of the actual small-radius remainder.
The exponent q>0 and implied constant precede the choice of η, dyadic
cutoff and lattice mass. Supremum norm, not number of marked sites in
the box, controls the spatial observable. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators

theorem uniform_marked_submass {lam a b : ℝ} (P : NearCriticalSpatialPath lam)
    (scalar : HasWindowShellEstimates P) (ap:0<a) (bp:0≤b)
    {m : ℕ} (φ : Fin m→(ℝ×ℝ)→ᵇℝ≥0) :
    ∃ (q C:ℝ),0<q ∧ 0≤C ∧ ∀ᶠ R:ℝ in atTop, ∀ {η:ℝ}, 0<η → η≤1 →
      ∀ N:ℕ,(2:ℝ)^N≤η*R →
      ∀ n:ℕ,2≤n → a*R^volumeExponent ≤ (n:ℝ) → (n:ℝ) ≤ b*R^volumeExponent →
      R^(armExponent+volumeExponent) *
        |markedAtom φ (P.p R) R n-markedRadiusAtom φ (P.p R) R (2^N) n| ≤ C*η^q := by
  obtain ⟨D,C,_,dp,cp,_,gap,est⟩:=scalar 0
  obtain ⟨B,hB,bnd⟩:=shapeTestProd_control φ
  let β:=armExponent+volumeExponent
  let q:=volumeExponent*D-β
  have qp : 0<q := by simpa [q,β] using gap
  let T:=C*(1-(1/2:ℝ)^q)⁻¹
  have tp : 0≤T := mul_nonneg cp (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) qp).le))
  let C' := (B*b^m)*T/a^D
  have cp' : 0≤C' := div_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg bp _)) tp) (Real.rpow_nonneg ap.le _)
  refine ⟨q,C',qp,cp',?_⟩
  filter_upwards [est,eventually_ge_atTop (1:ℝ)] with R e R1
  intro η _ηp η1 N hrs n n2 low high
  have Rp:=zero_lt_one.trans_le R1
  have np:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  let r:ℝ:=(2:ℝ)^N
  have rp:0<r:=by dsimp only [r]; positivity
  obtain ⟨J,JR,RJ⟩:=exists_nat_pow_near R1 (by norm_num : (1:ℝ)<2)
  have NJ : N≤J := by
    by_contra hn
    have dd:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show J+1≤N by omega)
    have hR : η*R ≤ R := by simpa only [one_mul] using mul_le_mul_of_nonneg_right η1 Rp.le
    linarith only [dd,hrs,RJ,hR]
  obtain ⟨h,_⟩ := e J JR RJ n n2
  have raw := dyadic_submass_power (P.p R) N n2 dp cp qp (fun k hk=>by simpa [β,diff] using h k (hk.trans_le NJ))
  change |fullVolumeMass (P.p R) n - lastShellMass (P.p R) r n| ≤ T*r^(-β)*(r^volumeExponent/(n:ℝ))^D at raw
  have small := marked_atom_small_radius φ hB bnd (P.p R) Rp (2^N) n bp
    ((div_le_iff₀ (Real.rpow_pos_of_pos Rp _)).mpr high)
  rw [Nat.cast_pow,Nat.cast_ofNat] at small
  have ss := small.trans (mul_le_mul_of_nonneg_left raw (mul_nonneg hB (pow_nonneg bp _)))
  have scaled := submass_scale (r:=r) (R:=R) (v:=(n:ℝ)) (δ:=a) (η:=η) (d:=volumeExponent) (β:=β) (D:=D) rp Rp np ap hrs low dp qp.le
  calc
    _ ≤ R^β*(B*b^m*(T*r^(-β)*(r^volumeExponent/(n:ℝ))^D)) :=
      mul_le_mul_of_nonneg_left ss (Real.rpow_nonneg Rp.le _)
    _ = (B*b^m*T)*(R^β*(r^(-β)*(r^volumeExponent/(n:ℝ))^D)) := by ring
    _ ≤ (B*b^m*T)*(η^q/a^D) := mul_le_mul_of_nonneg_left scaled (mul_nonneg (mul_nonneg hB (pow_nonneg bp _)) tp)
    _ = _ := by dsimp only [C'];ring

#print axioms uniform_marked_submass
end KiwiLean.R404.Triangular
end

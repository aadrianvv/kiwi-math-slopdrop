import KiwiLean.P6a.ScalarBasic
import Mathlib

/-! P6b §3. Entropy and the exact prefactor on the branch with t large
masses and one small mass (the paper's k is t+1). -/
namespace KiwiLean.P6b.Deletion
open KiwiLean.P6a Filter
open scoped Topology
noncomputable section

def massGap (t : ℕ) (p : ℝ) :=
  Real.sqrt ((((t : ℝ)+1)*p-1)/t)

def largeMass (t : ℕ) (p : ℝ) := (1+massGap t p)/((t : ℝ)+1)
def smallMass (t : ℕ) (p : ℝ) := 1-(t : ℝ)*largeMass t p

def prefactor (t : ℕ) (p : ℝ) :=
  (2*Real.pi)^((t : ℝ)/2) * Real.sqrt ((largeMass t p)^t * smallMass t p)

def entropySlope (t : ℕ) (p : ℝ) :=
  -(Real.log (largeMass t p)-Real.log (smallMass t p)) /
    (2*(largeMass t p-smallMass t p))

variable {t : ℕ} {p : ℝ} {H : ℝ → ℝ}

private theorem rad_pos (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) :
    0 < (((t : ℝ)+1)*p-1)/t := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have h := (div_lt_iff₀ (by positivity : 0 < (t : ℝ)+1)).mp hl
  exact div_pos (by linarith) ht'

/-- The gap, normalization, collision and positivity equations all hold
without any assumption that H is differentiable. -/
theorem mass_equations (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    0 < smallMass t p ∧ smallMass t p < largeMass t p ∧
    largeMass t p - smallMass t p = massGap t p ∧
    (t : ℝ)*largeMass t p + smallMass t p = 1 ∧
    (t : ℝ)*(largeMass t p)^2 + (smallMass t p)^2 = p := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hk : 0 < (t : ℝ)+1 := by positivity
  have hp := rad_pos ht hl
  have hg : 0 < massGap t p := Real.sqrt_pos.mpr hp
  have he : (t : ℝ)*(massGap t p)^2 = ((t : ℝ)+1)*p-1 := by
    unfold massGap
    rw [Real.sq_sqrt hp.le]
    field_simp
  have hu' := (lt_div_iff₀ ht').mp hu
  have htg : (t : ℝ)*massGap t p < 1 := by
    have hh : ((t : ℝ)*massGap t p)^2 < (1 : ℝ)^2 := by
      calc
        _ = (t : ℝ)*(((t : ℝ)+1)*p-1) := by rw [← he]; ring
        _ < _ := by linarith only [mul_lt_mul_of_pos_right hu' hk]
    nlinarith
  have ha : ((t : ℝ)+1)*largeMass t p = 1+massGap t p := by
    unfold largeMass
    field_simp
  have hm : (t : ℝ)*largeMass t p + smallMass t p = 1 := by unfold smallMass; ring
  have hd : largeMass t p - smallMass t p = massGap t p := by linarith only [ha,hm]
  have hb : 0 < smallMass t p := by
    have e : ((t : ℝ)+1)*smallMass t p = 1-(t : ℝ)*massGap t p := by
      linear_combination hm - (t : ℝ)*hd
    exact pos_of_mul_pos_right (by rw [e]; linarith) hk.le
  refine ⟨hb,by linarith only [hd,hg],hd,hm,?_⟩
  apply mul_left_cancel₀ hk.ne'
  calc
    _ = ((t : ℝ)*largeMass t p + smallMass t p)^2 +
        (t : ℝ)*(largeMass t p - smallMass t p)^2 := by ring
    _ = _ := by rw [hd,hm,he]; ring

/-- Identify the explicit branch with the *actual* P6a entropy profile,
rather than postulating a local closed formula for H. -/
theorem profile_on_branch (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    H p = -((t : ℝ)*(largeMass t p*Real.log (largeMass t p)) +
      smallMass t p*Real.log (smallMass t p)) := by
  obtain ⟨hb,hba,_,hm,hq⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  let a := largeMass t p
  let b := smallMass t p
  let z := b/a
  have hz : z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos hb ha).le,(div_le_one ha).mpr hba.le⟩
  have hza : z*a = b := div_mul_cancel₀ _ ha.ne'
  have he : (t : ℝ)+z = a⁻¹ := by
    apply mul_right_cancel₀ ha.ne'
    rw [add_mul,hza,inv_mul_cancel₀ ha.ne']
    exact hm
  have hx : Scalar.X t z = p := by
    rw [Scalar.X,he,inv_pow,div_inv_eq_mul]
    have hh : (t : ℝ)*a^2+b^2=p := hq
    rw [← hza] at hh
    linarith only [hh]
  have hv := h t ht z hz
  rw [hx,Scalar.H,he,Real.log_inv,div_inv_eq_mul] at hv
  have hlog : Real.log z = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'
  rw [hv,hlog]
  change -Real.log a-z*(Real.log b-Real.log a)*a =
    -((t : ℝ)*(a*Real.log a)+b*Real.log b)
  have hmass : (t : ℝ)*a+b = 1 := hm
  linear_combination Real.log a * hmass + (Real.log a - Real.log b) * hza

theorem largeMass_strict (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) :
    HasStrictDerivAt (largeMass t) (1/(2*(t : ℝ)*massGap t p)) p := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hk : 0 < (t : ℝ)+1 := by positivity
  have hp := rad_pos ht hl
  have hg : 0 < massGap t p := Real.sqrt_pos.mpr hp
  have hrad : HasStrictDerivAt (fun q : ℝ ↦ (((t : ℝ)+1)*q-1)/t)
      (((t : ℝ)+1)/t) p := by
    refine ((((hasStrictDerivAt_id p).const_mul ((t : ℝ)+1)).sub
      (hasStrictDerivAt_const p (1 : ℝ))).div_const (t : ℝ)).congr_deriv ?_
    ring
  refine (((hrad.sqrt hp.ne').const_add 1).div_const ((t : ℝ)+1)).congr_deriv ?_
  change (((t : ℝ)+1)/t/(2*massGap t p))/((t : ℝ)+1) = _
  field_simp

private theorem mul_log_strict {f : ℝ → ℝ} {d : ℝ} (hd : HasStrictDerivAt f d p)
    (hf : 0 < f p) :
    HasStrictDerivAt (fun x ↦ f x * Real.log (f x)) (d*(Real.log (f p)+1)) p := by
  refine (hd.mul (hd.log hf.ne')).congr_deriv ?_
  rw [mul_div_cancel₀ _ hf.ne']
  ring

theorem profile_strict (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    HasStrictDerivAt H (entropySlope t p) p := by
  obtain ⟨hb,hba,hd,_,_⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hg : 0 < massGap t p := Real.sqrt_pos.mpr (rad_pos ht hl)
  let d := 1/(2*(t : ℝ)*massGap t p)
  have hA : HasStrictDerivAt (largeMass t) d p := largeMass_strict ht hl
  have hB : HasStrictDerivAt (smallMass t) (-((t : ℝ)*d)) p :=
    (hA.const_mul (t : ℝ)).const_sub 1
  have hE := (((mul_log_strict hA ha).const_mul (t : ℝ)).add (mul_log_strict hB hb)).neg
  have hval : -((t : ℝ)*(d*(Real.log (largeMass t p)+1)) +
      (-((t : ℝ)*d))*(Real.log (smallMass t p)+1)) = entropySlope t p := by
    unfold entropySlope d
    rw [hd]
    field_simp
    ring
  refine (hE.congr_deriv hval).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hl,gt_mem_nhds hu] with q hlo hhi
  exact (profile_on_branch h ht hlo hhi).symm

theorem prefactor_continuous (t : ℕ) : Continuous (prefactor t) := by
  unfold prefactor smallMass largeMass massGap
  fun_prop

theorem prefactor_pos (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    0 < prefactor t p := by
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  unfold prefactor
  positivity

theorem slope_identity (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    -2*entropySlope t p =
      (Real.log (largeMass t p)-Real.log (smallMass t p)) /
        (largeMass t p-smallMass t p) := by
  have hh := sub_pos.mpr (mass_equations ht hl hu).2.1
  unfold entropySlope
  field_simp

#print axioms mass_equations
#print axioms profile_on_branch
#print axioms profile_strict
#print axioms prefactor_pos
#print axioms slope_identity
end
end KiwiLean.P6b.Deletion

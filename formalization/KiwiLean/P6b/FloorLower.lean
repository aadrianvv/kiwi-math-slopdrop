import KiwiLean.P6b.FloorEntropy

/-! A uniform lower comparison for the floor construction. A tangent
inequality for x log x bounds the rounding loss at a moving center.
No claim of a universal 1+o(1) rounding factor is needed here. -/
namespace KiwiLean.P6b.FloorParts
open Filter Finset Topology
noncomputable section

def fracBig (n : ℕ) (u : ℝ) : ℝ := (big n u : ℝ) / n
def fracSmall (t n : ℕ) (u : ℝ) : ℝ := (small t n u : ℝ) / n

def floorCoeff (t : ℕ) (u v x y : ℝ) : ℝ :=
  (2*Real.pi)^((t : ℝ)/2) * ((Real.sqrt x)^t * Real.sqrt y) *
    Real.exp (-(t : ℝ)*(Real.log u - Real.log v))

def bulk (t n : ℕ) (u v : ℝ) : ℝ :=
  (n : ℝ)^((t : ℝ)/2) *
    Real.exp ((n : ℝ)*((t : ℝ)*(u * Real.log u) + v * Real.log v))

private theorem tangent {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    x * Real.log u + x - u ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hx)
  rw [Real.log_div hu.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (u/x), mul_div_cancel₀ _ hx.ne',mul_one] at h'
  linarith only [h']

/-- The loss in n times negative entropy is bounded by the log-ratio of
the two target masses times t, not by a term growing with n. -/
theorem floor_entropy_lower {t n : ℕ} {u v : ℝ} (hn : 0 < n) (hv : 0 < v)
    (huv : v < u) (hm : (t : ℝ)*u+v = 1)
    (hx : 0 < fracBig n u) (hy : 0 < fracSmall t n u) :
    -(t : ℝ)*(Real.log u - Real.log v) +
      (n : ℝ)*((t : ℝ)*(u * Real.log u) + v * Real.log v) ≤
    (n : ℝ)*((t : ℝ)*(fracBig n u * Real.log (fracBig n u)) +
      fracSmall t n u * Real.log (fracSmall t n u)) := by
  let x := fracBig n u
  let y := fracSmall t n u
  have hu := hv.trans huv
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : (n : ℝ)*x = n*u-error n u := by
    unfold x fracBig error
    rw [mul_div_cancel₀ _ hn'.ne',sub_sub_cancel]
  have h₂ : (n : ℝ)*y = n*v + (t : ℝ)*error n u := by
    unfold y fracSmall
    rw [mul_div_cancel₀ _ hn'.ne',small_eq n hu.le hv.le hm]
  have hid : (n : ℝ)*((t : ℝ)*(x*Real.log u+x-u)+(y*Real.log v+y-v)) =
      (n : ℝ)*((t : ℝ)*(u*Real.log u)+v*Real.log v) -
        (t : ℝ)*error n u*(Real.log u-Real.log v) := by
    linear_combination (t : ℝ)*(Real.log u+1)*h₁ + (Real.log v+1)*h₂
  have hgap := sub_nonneg.mpr (Real.log_le_log hv huv.le)
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (error_bounds n hu.le).2.le (Nat.cast_nonneg (α:=ℝ) t)) hgap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (tangent hx hu) (Nat.cast_nonneg (α:=ℝ) t))
      (tangent hy hv)) hn'.le)
  change _ ≤ (n : ℝ)*((t : ℝ)*(x*Real.log u+x-u)+(y*Real.log v+y-v))
  rw [hid]
  linarith only [he]

private theorem root_identity (t n : ℕ) :
    Real.sqrt (2*(n : ℝ)*Real.pi)^t =
      (2*Real.pi)^((t : ℝ)/2) * (n : ℝ)^((t : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    show (1/(2:ℝ)) * (t : ℝ) = (t : ℝ)/2 by ring,
    ← Real.mul_rpow (by positivity) (by positivity),
    show 2*Real.pi*(n : ℝ) = 2*(n : ℝ)*Real.pi by ring]

private theorem mass_identity (t n : ℕ) (u : ℝ) :
    massPrefactor (parts t n u) n =
      ((2*Real.pi)^((t : ℝ)/2) * (n : ℝ)^((t : ℝ)/2)) *
      ((Real.sqrt (fracBig n u))^t * Real.sqrt (fracSmall t n u)) *
      Real.exp ((n : ℝ)*((t : ℝ)*(fracBig n u * Real.log (fracBig n u)) +
        fracSmall t n u * Real.log (fracSmall t n u))) := by
  rw [massPrefactor,Fintype.card_fin,Nat.add_sub_cancel,root_identity,
    Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
  simp [parts,fracBig,fracSmall,nsmul_eq_mul,div_pow]

theorem floor_mass_lower {t n : ℕ} {u v : ℝ} (hn : 0 < n) (hv : 0 < v)
    (huv : v < u) (hm : (t : ℝ)*u+v = 1)
    (hx : 0 < fracBig n u) (hy : 0 < fracSmall t n u) :
    floorCoeff t u v (fracBig n u) (fracSmall t n u) * bulk t n u v ≤
      massPrefactor (parts t n u) n := by
  rw [mass_identity]
  have hh := Real.exp_le_exp.mpr (floor_entropy_lower hn hv huv hm hx hy)
  rw [Real.exp_add] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  unfold floorCoeff bulk
  exact le_of_eq (by ring)

variable {a b C : ℝ} {u v P : ℕ → ℝ} {t : ℕ}

theorem floor_fractions (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (ha : 0 < a) (hb : 0 < b) (hm : ∀ᶠ n in atTop, (t : ℝ)*u n+v n = 1) :
    Tendsto (fun n ↦ fracBig n (u n)) atTop (𝓝 a) ∧
    Tendsto (fun n ↦ fracSmall t n (u n)) atTop (𝓝 b) := by
  have he : ∀ᶠ n in atTop, 0 ≤ error n (u n) ∧ error n (u n) < 1 :=
    (hu.eventually_const_lt ha).mono (fun n hn ↦ error_bounds n hn.le)
  have he' : Tendsto (fun n ↦ error n (u n) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (he.mono (fun _ h ↦ h.1))
      (he.mono (fun _ h ↦ h.2.le)) tendsto_natCast_atTop_atTop
  have h₁ := hu.sub he'
  have h₂ := hv.add (he'.const_mul (t : ℝ))
  rw [sub_zero] at h₁
  rw [mul_zero,add_zero] at h₂
  constructor
  · refine h₁.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [fracBig,error,sub_div,mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity),
      sub_sub_cancel]
  · refine h₂.congr' ?_
    filter_upwards [hm,hu.eventually_const_lt ha,hv.eventually_const_lt hb,
      eventually_gt_atTop (0 : ℕ)] with n h hn hn' hpos
    rw [fracSmall,small_eq n hn.le hn'.le h,add_div,
      mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity),mul_div_assoc]

/-- At fixed limiting masses and positive limiting prefactor the actual
rounded weight is at least a constant multiple of the moving smooth scale. -/
theorem weight_lower (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hb : 0 < b) (hab : b < a) (hm : ∀ᶠ n in atTop, (t : ℝ)*u n+v n = 1)
    (hP : Tendsto P atTop (𝓝 C)) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * (P n * bulk t n (u n) (v n)) ≤
      (weight t n (u n) : ℝ) / n.factorial := by
  have ha := hb.trans hab
  obtain ⟨hx,hy⟩ := floor_fractions hu hv ha hb hm
  let D := floorCoeff t a b a b
  have hD : 0 < D := by unfold D floorCoeff; positivity
  let c := D/(4*C)
  have hc : 0 < c := by unfold c; positivity
  have hc' : 2*c*C = D/2 := by unfold c; field_simp; norm_num
  have hr : Tendsto (fun n ↦ floorCoeff t (u n) (v n) (fracBig n (u n))
      (fracSmall t n (u n))) atTop (𝓝 D) := by
    have hlog := (hu.log ha.ne').sub (hv.log hb.ne')
    exact (((hx.sqrt.pow t).mul hy.sqrt).const_mul ((2*Real.pi)^((t : ℝ)/2))).mul
      ((hlog.const_mul (-(t : ℝ))).rexp)
  have hcoef := (hr.sub (hP.const_mul (2*c))).eventually_const_lt
    (show 0 < D-2*c*C by rw [hc']; linarith)
  have hw := (weight_mass_relative t u v hu hv ha hb hm).eventually_const_lt
    (show (1:ℝ)/2 < 1 by norm_num)
  have huv := (hu.sub hv).eventually_const_lt (sub_pos.mpr hab)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),hm,huv,hv.eventually_const_lt hb,
    hx.eventually_const_lt ha,hy.eventually_const_lt hb,hcoef,hw]
    with n hn hmn huv' hv' hx' hy' hcn hwn
  have hp : 0 < (weight t n (u n) : ℝ) / n.factorial := by unfold weight; positivity
  have hmass := (div_pos_iff_of_pos_left hp).mp (lt_trans (by norm_num) hwn)
  have h₁ := (lt_div_iff₀ hmass).mp hwn
  have h₂ := (mul_le_mul_of_nonneg_right (sub_pos.mp hcn).le
    (show 0 ≤ bulk t n (u n) (v n) by unfold bulk; positivity)).trans
      (floor_mass_lower hn hv' (sub_pos.mp huv') hmn hx' hy')
  linarith only [h₁,h₂]

#print axioms floor_entropy_lower
#print axioms floor_mass_lower
#print axioms floor_fractions
#print axioms weight_lower
end
end KiwiLean.P6b.FloorParts

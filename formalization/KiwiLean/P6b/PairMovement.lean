import KiwiLean.P6b.FloorPhase

/-! The two-part baseline with q omitted vertices. For a small-class
offset tending to d, the baseline multiplier is exp(-L d + A q).
Here x may be any moving target on the two-part branch. -/
namespace KiwiLean.P6b.Deletion
open KiwiLean.P6a KiwiLean.P6b.FloorParts Filter
open scoped Topology
noncomputable section

def pairCollision (m j : ℕ) : ℝ :=
  ((m:ℝ)^2 + (j:ℝ)^2) / ((m+j:ℕ):ℝ)^2

variable {H : ℝ → ℝ} {p a b d : ℝ} {q : ℕ}

/-- An integral two-part split is its own floor witness at its own
density. This recovers exact Stirling asymptotics even for arbitrary
moving integer sizes, provided that they lie on the two-part branch. -/
theorem pair_integral {m j : ℕ} (hj : 0 < j) (hm : j < m) :
    Int.fract (((m+j:ℕ):ℝ) * largeMass 1 (pairCollision m j)) = 0 ∧
    weight 1 (m+j) (largeMass 1 (pairCollision m j)) = m.factorial * j.factorial := by
  let n := ((m+j:ℕ):ℝ)
  have hn : 0 < n := by dsimp only [n]; positivity
  have hb : 0 < (j:ℝ)/n := by positivity
  have hba : (j:ℝ)/n < (m:ℝ)/n := (div_lt_div_iff_of_pos_right hn).mpr (Nat.cast_lt.mpr hm)
  have hs : ((1:ℕ):ℝ)*((m:ℝ)/n)+(j:ℝ)/n = 1 := by
    rw [Nat.cast_one,one_mul,← add_div,← Nat.cast_add,div_self hn.ne']
  have hq : ((1:ℕ):ℝ)*((m:ℝ)/n)^2+((j:ℝ)/n)^2 = pairCollision m j := by
    rw [Nat.cast_one,one_mul,div_pow,div_pow,← add_div]
    rfl
  have he : n * largeMass 1 (pairCollision m j) = m := by
    rw [(identify_branch (t := 1) le_rfl hb hba hs hq).2.2.1,mul_div_cancel₀ _ hn.ne']
  have hbig : big (m+j) (largeMass 1 (pairCollision m j)) = m := by
    unfold big
    rw [he,Nat.floor_natCast]
  rw [he,Int.fract_natCast]
  simp [weight,small,hbig]

private theorem pair_exponent (h : Scalar.Profile H)
    (hl : 1/((1:ℝ)+1) < p) (hu : p < 1/(1:ℝ)) (q d : ℝ) :
    let a := largeMass 1 p
    let b := smallMass 1 p;
    -(-q*H p + (2*q*p-2*(a*q+(a-b)*d))*entropySlope 1 p) =
      -Real.log (a/b)*d + (-Real.log a)*q := by
  intro a b
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by simpa using hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  obtain ⟨hb,hba,_,hs,hc⟩ := mass_equations (t := 1) le_rfl hlo hhi
  have he := profile_on_branch h (t := 1) le_rfl hlo hhi
  simp only [Nat.cast_one,one_mul] at hs hc he
  have hpa : a-p = b*(a-b) := by
    change a+b = 1 at hs
    change a^2+b^2 = p at hc
    rw [← hc]
    linear_combination -a*hs
  have hsl : 2*(a-b)*entropySlope 1 p = -(Real.log a-Real.log b) := by
    have hne : a-b ≠ 0 := (sub_pos.mpr hba).ne'
    change 2*(a-b) * (-(Real.log a-Real.log b)/(2*(a-b))) = _
    exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne)
  rw [Real.log_div (hb.trans hba).ne' hb.ne']
  calc
    _ = q*H p + (b*q+d)*(2*(a-b)*entropySlope 1 p) := by
      linear_combination 2*q*entropySlope 1 p*hpa
    _ = _ := by
      rw [hsl]
      change H p = -(a * Real.log a + b * Real.log b) at he
      change a+b = 1 at hs
      rw [he]
      linear_combination -q*Real.log a*hs

variable {N m j : ℕ → ℕ} {x : ℕ → ℝ}

/-- The exact correction in the one-step change of collision density. -/
private theorem pair_step {n m j : ℕ} {x : ℝ} (he : m+j+q = n) (hw : 0 < m+j)
    (hs : a+b = 1) (hc : a^2+b^2 = x) (hd : d = (j:ℝ)-(n:ℝ)*b) :
    ((n:ℝ)-q)^2 * pairCollision m j +
      2*((n:ℝ)*(a*q + (a-b)*d) - (((q:ℝ)+d)^2 + d^2)/2) = (n:ℝ)^2*x + 0 := by
  have hn : (m:ℝ) + j + q = n := by exact_mod_cast he
  have hn' : (n:ℝ)-q = ((m+j:ℕ):ℝ) := by rw [Nat.cast_add]; linarith
  have hm : (m:ℝ) = (n:ℝ)*a-q-d := by linear_combination hn + hd - (n:ℝ)*hs
  have hj : (j:ℝ) = (n:ℝ)*b+d := by linarith
  have hpos : 0 < ((m+j:ℕ):ℝ) := Nat.cast_pos.mpr hw
  rw [hn',pairCollision,mul_div_cancel₀ _ (pow_pos hpos 2).ne',hm,hj,← hc]
  ring

theorem pair_movement (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (q : ℕ) (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hsize : ∀ᶠ i in atTop, m i + j i + q = N i)
    (hd : Tendsto (fun i ↦ (j i:ℝ) - (N i:ℝ)*smallMass 1 (x i)) atTop (𝓝 d)) :
    Tendsto (fun i ↦ pairCollision (m i) (j i)) atTop (𝓝 p) ∧
    Tendsto (fun i ↦ normalizer (prefactor 1) H (1/2) ((N i:ℝ)-q) (pairCollision (m i) (j i)) /
      normalizer (prefactor 1) H (1/2) (N i) (x i)) atTop
      (𝓝 (Real.exp (-Real.log (largeMass 1 p / smallMass 1 p)*d + (-Real.log (largeMass 1 p))*q))) := by
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  let n (i : ℕ) := (N i:ℝ)
  let a (i : ℕ) := largeMass 1 (x i)
  let b (i : ℕ) := smallMass 1 (x i)
  let D (i : ℕ) := (j i:ℝ) - n i * b i
  let y (i : ℕ) := pairCollision (m i) (j i)
  let z := largeMass 1 p*q + (largeMass 1 p - smallMass 1 p)*d
  let r (i : ℕ) := n i*(a i*q+(a i-b i)*D i) - (((q:ℝ)+D i)^2 + (D i)^2)/2
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hc : Continuous (smallMass 1) := by unfold smallMass largeMass massGap; fun_prop
  have hA : Tendsto a atTop (𝓝 (largeMass 1 p)) :=
    (largeMass_strict (t := 1) le_rfl hlo).hasDerivAt.continuousAt.tendsto.comp hx
  have hB : Tendsto b atTop (𝓝 (smallMass 1 p)) := (hc.tendsto p).comp hx
  have hD : Tendsto D atTop (𝓝 d) := hd
  have hr : Tendsto (fun i ↦ r i/n i) atTop (𝓝 z) := by
    have h₁ := (hA.mul_const (q:ℝ)).add ((hA.sub hB).mul hD)
    have h₂ := ((((hD.const_add (q:ℝ)).pow 2).add (hD.pow 2)).div_const 2).div_atTop hn
    have h₃ := h₁.sub h₂
    rw [sub_zero] at h₃
    refine h₃.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    dsimp only [r]
    rw [sub_div,mul_div_cancel_left₀ _ hi.ne']
  have he : ∀ᶠ i in atTop, (n i-q)^2*y i + 2*r i = (n i)^2*x i + 0 := by
    filter_upwards [hsize,hN.eventually (eventually_gt_atTop q),
      hx.eventually_const_lt hlo,hx.eventually_lt_const hhi] with i hi hk h₁ h₂
    obtain ⟨_,_,_,hs,hq⟩ := mass_equations (t := 1) le_rfl h₁ h₂
    simp only [Nat.cast_one,one_mul] at hs hq
    exact pair_step (d := D i) hi (by omega) hs hq rfl
  have hd₀ : ∀ᶠ _i : ℕ in atTop, (0:ℝ) ≤ 0 := Eventually.of_forall (fun _ ↦ le_rfl)
  have hd₄ : ∀ᶠ _i : ℕ in atTop, (0:ℝ) ≤ 4 := Eventually.of_forall (fun _ ↦ by norm_num)
  refine ⟨(step_limits (c := q) (d := fun _ ↦ 0) (y := y) hn hx hr hd₀ hd₄ he).1,?_⟩
  have ht := normalizer_limit (α := 1/2) (c := q) (d := fun _ ↦ 0) (y := y)
    (prefactor_continuous 1).continuousAt (prefactor_pos (t := 1) le_rfl hlo hhi).ne'
    (profile_strict h (t := 1) le_rfl hlo hhi) hn hx hr hd₀ hd₄ he
  have hi := ht.inv₀ (Real.exp_ne_zero _)
  have hh := pair_exponent h (by simpa using hlo) (by simpa using hhi) q d
  dsimp only [z] at hi
  rw [← Real.exp_neg,hh] at hi
  simpa only [inv_div] using hi

#print axioms pair_integral
#print axioms pair_movement
end
end KiwiLean.P6b.Deletion

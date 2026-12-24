import KiwiLean.P6b.TwoPartCandidates
import KiwiLean.P6b.PairBaseline
import KiwiLean.P6b.ExtremalScale

/-! P6b §4: relative construction inequalities along arbitrary sequences
with a convergent displacement. The integer deficit need not converge. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.FloorParts KiwiLean.P6b.Extremes
open Filter Topology Finset
noncomputable section

def offset (p : ℝ) (n j : ℕ) : ℝ := (j:ℝ) - n*smallMass 1 (cap p n)

def exponential (p : ℝ) (q : ℕ) (d : ℝ) : ℝ :=
  Real.exp (-Real.log (largeMass 1 p / smallMass 1 p)*d + (-Real.log (largeMass 1 p))*q)

def plusScore (p : ℝ) (n q j h : ℕ) : ℝ :=
  exponential p q (offset p n j) * plusFactor (smallMass 1 p) q h

def minusScore (p : ℝ) (n q j h : ℕ) : ℝ :=
  exponential p q (offset p n j) / minusCost (smallMass 1 p) q h

def Constructed (H : ℝ → ℝ) (p ε : ℝ) (n q j h : ℕ) : Prop :=
  (1-ε)*plusScore p n q j h ≤ plusRatio 1 H p n ∧
  (1-ε)*minusScore p n q j h * minusRatio 1 H p n ≤ 1

theorem minusCost_ge_one {b : ℝ} (hb : 0 ≤ b) (q h : ℕ) :
    1 ≤ minusCost b q h := by
  by_cases hq : q = 0
  · rw [minusCost,ite_eq_left hq]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · rw [minusCost,ite_eq_right hq,series]
    have H := single_le_sum (f := fun r : ℕ ↦ b^r) (fun r _ ↦ pow_nonneg hb r)
      (show 0 ∈ range (h+1) by simp)
    simpa only [pow_zero] using H

private theorem multiply_factors {x y b T R : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hb : 0 ≤ b) (hb' : b < 1) (hT : 0 ≤ T) (h₁ : T ≤ R)
    (h₂ : T*(1-b) ≤ R*(1-y)) (h₃ : T*(1+|x-b|/((1-x)*(1-b))) ≤ R)
    (q h : ℕ) :
    T * plusFactor b q h ≤ R * plusFactor y q h ∧
    T * minusCost x q h ≤ R * minusCost b q h := by
  by_cases hq : q = 0
  · simp only [plusFactor,minusCost,ite_eq_left hq]
    exact ⟨mul_le_mul_of_nonneg_right h₁ (by positivity),
      mul_le_mul_of_nonneg_right h₁ (by positivity)⟩
  simp only [plusFactor,minusCost,ite_eq_right hq]
  constructor
  · have H (z : ℝ) : U z h * ((h:ℝ)+1) = (1-z)*h+1 := by
      unfold U
      field_simp
      ring
    apply (mul_le_mul_iff_left₀ (show 0 < (h:ℝ)+1 by positivity)).mp
    rw [mul_assoc,mul_assoc R,H,H]
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg h),h₁]
  · have H : 1 ≤ series b h := by
      simpa only [minusCost,ite_eq_right hq] using minusCost_ge_one hb q h
    have hu := (abs_le.mp (series_lipschitz hx hx' hb hb' h)).2
    have hd := mul_le_mul_of_nonneg_left hu hT
    have hs := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h₁)
    linarith only [hd,hs,h₃]

variable {H : ℝ → ℝ} {p d ε : ℝ} {N m j : ℕ → ℕ}

private theorem fraction_limits (q : ℕ) (hn : Tendsto N atTop atTop)
    (hsize : ∀ᶠ i in atTop, m i+j i+q = N i)
    (hd : Tendsto (fun i ↦ offset p (N i) (j i)) atTop (𝓝 d)) :
    Tendsto (fun i ↦ smallFrac (m i) (j i)) atTop (𝓝 (smallMass 1 p)) ∧
    Tendsto (fun i ↦ mass (m i) (j i)) atTop (𝓝 (smallMass 1 p)) := by
  have hn' : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hc : Continuous (smallMass 1) := by unfold smallMass largeMass massGap; fun_prop
  have hj : Tendsto (fun i ↦ (j i:ℝ)/N i) atTop (𝓝 (smallMass 1 p)) := by
    have hh := (hd.div_atTop hn').add ((hc.tendsto p).comp (cap_tendsto_aux p hn'))
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hn'.eventually (eventually_gt_atTop 0)] with i hi
    simp only [offset,Function.comp_apply,sub_div,mul_div_cancel_left₀ _ hi.ne',sub_add_cancel]
  have hw : Tendsto (fun i ↦ ((m i:ℝ)+j i)/N i) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (hn'.const_div_atTop (q:ℝ))
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hsize,hn'.eventually (eventually_gt_atTop 0)] with i hsz hi
    have he : (m i:ℝ)+j i+q = N i := by exact_mod_cast hsz
    field_simp
    linarith only [he]
  have h₁ := hn'.const_div_atTop (1:ℝ)
  constructor
  · have hh := hj.div hw one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [hn'.eventually (eventually_gt_atTop 0)] with i hi
    exact div_div_div_cancel_right₀ hi.ne' _ _
  · have hJ := hj.add h₁
    have hW := hw.add h₁
    rw [add_zero] at hJ hW
    have hh := hJ.div hW one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [hn'.eventually (eventually_gt_atTop 0)] with i hi
    change ((j i:ℝ)/N i+1/N i)/(((m i:ℝ)+j i)/N i+1/N i) = _
    rw [← add_div,← add_div,div_div_div_cancel_right₀ hi.ne']
    rfl

theorem sequence_construction (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (q : ℕ) (hn : Tendsto N atTop atTop)
    (hsize : ∀ᶠ i in atTop, m i+j i+q = N i)
    (hd : Tendsto (fun i ↦ offset p (N i) (j i)) atTop (𝓝 d))
    (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ i in atTop, ∀ k : ℕ, edgeDeficit p (N i) (m i) (j i) ≤ k → k < j i →
      Constructed H p ε (N i) q (j i) k := by
  let b := smallMass 1 p
  let T (i : ℕ) := (1-ε)*exponential p q (offset p (N i) (j i))
  let R (i : ℕ) := coreFraction (m i) (j i) / movingB 1 H p (N i)
  let x (i : ℕ) := smallFrac (m i) (j i)
  let y (i : ℕ) := mass (m i) (j i)
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  obtain ⟨hb,hba,_,hs,_⟩ := mass_equations (t := 1) le_rfl hlo hhi
  simp only [Nat.cast_one,one_mul] at hs
  have hb' : b < 1 := by dsimp only [b]; linarith
  have hr : Tendsto R atTop (𝓝 (exponential p q d)) := by
    simpa only [R,coreFraction,movingB,Nat.cast_one,exponential] using
      (pair_baseline h hl hu q hn (cap_tendsto_aux p
        (tendsto_natCast_atTop_atTop.comp hn)) hsize hd)
  have ht : Tendsto T atTop (𝓝 ((1-ε)*exponential p q d)) := by
    have he : Continuous (exponential p q) := by unfold exponential; fun_prop
    exact ((he.tendsto d).comp hd).const_mul _
  have hx : Tendsto x atTop (𝓝 b) := (fraction_limits q hn hsize hd).1
  have hy : Tendsto y atTop (𝓝 b) := (fraction_limits q hn hsize hd).2
  have hc := sub_pos.mpr hb'
  have hg := (hx.sub_const b).abs.div
    (((tendsto_const_nhds (x := (1:ℝ))).sub hx).mul_const (1-b)) (mul_pos hc hc).ne'
  rw [sub_self,abs_zero,zero_div] at hg
  have ht' := ht.mul (hg.const_add 1)
  rw [add_zero,mul_one] at ht'
  have hr' := hr.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hy)
  have h₁ : (1-ε)*exponential p q d < exponential p q d :=
    mul_lt_of_lt_one_left (Real.exp_pos _) (sub_lt_self _ hε)
  filter_upwards [hsize,hn.eventually (movingB_pos H (t := 1) le_rfl hlo hhi),
    ht.eventually_lt hr h₁,(ht.mul_const (1-b)).eventually_lt hr'
      (mul_lt_mul_of_pos_right h₁ hc),ht'.eventually_lt hr h₁,hx.eventually_lt_const hb']
    with i hi hB htr hu' hv' hxi
  intro k hk hk'
  have hm : 0 < m i := by
    have H' : (0:ℝ) < (m i:ℝ)+j i := by
      exact_mod_cast (show 0 < m i + j i by omega)
    have hl' : (j i:ℝ) < (m i:ℝ)+j i := (div_lt_one H').mp hxi
    exact Nat.cast_pos.mp (show (0:ℝ) < m i by linarith)
  have hT : 0 ≤ T i := mul_nonneg (sub_nonneg.mpr hε'.le) (Real.exp_pos _).le
  have hR : 0 < R i := hT.trans_lt htr
  have hx₀ : 0 ≤ x i := by unfold x smallFrac; positivity
  obtain ⟨hp,hm'⟩ := multiply_factors hx₀ hxi hb.le hb' hT htr.le hu'.le hv'.le q k
  obtain ⟨hp₀,hm₀⟩ := finite_candidates hi.symm hm hk hk'
  have hcost : 0 < minusCost b q k := zero_lt_one.trans_le (minusCost_ge_one hb.le q k)
  have Hm : R i * minusRatio 1 H p (N i) ≤ minusCost (x i) q k := by
    dsimp only [R,minusRatio]
    rw [mul_comm (_/_),mul_assoc,mul_div_cancel₀ _ hB.ne']
    exact hm₀
  unfold Constructed plusScore minusScore
  rw [← mul_assoc,← mul_div_assoc]
  constructor
  · apply hp.trans
    unfold R plusRatio
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hp₀ hB.le
  · apply (mul_le_mul_iff_right₀ hR).mp
    change R i*(T i / minusCost b q k * minusRatio 1 H p (N i)) ≤ R i*1
    rw [mul_one,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left Hm (div_nonneg hT hcost.le)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hcost]
    exact hm'

#print axioms sequence_construction
end
end KiwiLean.P6b.TwoPart

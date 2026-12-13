import KiwiLean.P6b.TwoPartWindow

/-! The exact integer cutoff follows from the limiting deficit, even
at equality of the displacement and isolate slopes. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6b.Deletion KiwiLean.P6b.Extremes Filter Topology
noncomputable section

def raw (p : ℝ) (n q j : ℕ) :=
  (1-p)*(n.choose 2:ℝ) - (((n-(q+j))*j:ℕ):ℝ)

variable {p t : ℝ} {q : ℕ} {N J : ℕ → ℕ}

theorem raw_expansion {n j : ℕ} (hn : 0 < n) (hj : q+j ≤ n)
    (hl : 1/2 < cap p n) (hu : cap p n < 1) :
    let a := largeMass 1 (cap p n)
    let b := smallMass 1 (cap p n)
    let d := offset p n j
    raw p n q j = (n:ℝ)*((q:ℝ)*b-(a-b)*d) + d*(q+d) := by
  intro a b d
  obtain ⟨_,_,hs,hc⟩ := pair_profile hl hu
  change a+b = 1 at hs
  change a^2+b^2 = p+(1-p)/n at hc
  have he : (1-p)*(n.choose 2:ℝ) = (n:ℝ)^2*a*b := by
    have hh : 2*a*b = 1-(p+(1-p)/n) := by
      rw [← hc]
      linear_combination (a+b+1)*hs
    rw [Nat.cast_choose_two]
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have h₀ : (n:ℝ)*((1-p)/n) = 1-p := mul_div_cancel₀ _ hn'.ne'
    linear_combination -((n:ℝ)^2)/2*hh + (n:ℝ)/2*h₀
  have h₁ : (j:ℝ) = n*b+d := by
    change (j:ℝ) = n*b+((j:ℝ)-n*b)
    ring
  have h₂ : (n:ℝ)-(q+j:ℕ) = n*a-q-d := by
    rw [Nat.cast_add]
    linear_combination -(n:ℝ)*hs - h₁
  rw [raw,he,Nat.cast_mul,Nat.cast_sub hj,h₂,h₁]
  ring

theorem raw_limit (hl : 1/2 < p) (hu : p < 1) (q : ℕ) (hN : Tendsto N atTop atTop)
    (hsize : ∀ᶠ i in atTop, q+J i ≤ N i)
    (ht : Tendsto (fun i ↦ offset p (N i) (J i)) atTop (𝓝 t)) :
    Tendsto (fun i ↦ raw p (N i) q (J i) / N i) atTop
      (𝓝 ((q:ℝ)*smallMass 1 p -(largeMass 1 p-smallMass 1 p)*t)) ∧
    Tendsto (fun i ↦ (J i:ℝ)/N i) atTop (𝓝 (smallMass 1 p)) := by
  have hcap := (cap_tendsto p).comp hN
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have ca : Continuous (largeMass 1) := by unfold largeMass massGap; fun_prop
  have cb : Continuous (smallMass 1) := by unfold smallMass largeMass massGap; fun_prop
  have ha := (ca.tendsto p).comp hcap
  have hb := (cb.tendsto p).comp hcap
  constructor
  · have H := ((hb.const_mul (q:ℝ)).sub ((ha.sub hb).mul ht)).add
      ((ht.mul (ht.const_add (q:ℝ))).div_atTop hn)
    rw [add_zero] at H
    refine H.congr' ?_
    filter_upwards [hsize,hN.eventually (eventually_gt_atTop 0),
      hcap.eventually_const_lt hl,hcap.eventually_lt_const hu] with i hj hi h₁ h₂
    have hi' : (N i:ℝ) ≠ 0 := (Nat.cast_pos.mpr hi).ne'
    simp only [raw_expansion hi hj h₁ h₂,Function.comp_apply,add_div,mul_div_cancel_left₀ _ hi']
  · have H := (ht.div_atTop hn).add hb
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    simp only [offset,Function.comp_apply,sub_div,mul_div_cancel_left₀ _ hi.ne',sub_add_cancel]

theorem eventual_candidate (hl : 1/2 < p) (hu : p < 1) (hN : Tendsto N atTop atTop)
    (hsize : ∀ᶠ i in atTop, q+J i ≤ N i)
    (ht : Tendsto (fun i ↦ offset p (N i) (J i)) atTop (𝓝 t))
    (hs : q*smallMass 1 p ≤ (largeMass 1 p-smallMass 1 p)*t)
    (he : Real.exp (-2*slope p) ≤ exponential p q t) :
    (∀ᶠ i in atTop, (q,J i) ∈ candidates p (displacementCap p) (isolateCap p) (N i)) ∧
    (q*smallMass 1 p < (largeMass 1 p-smallMass 1 p)*t →
      ∀ᶠ i in atTop, burden p (N i) q (J i) = 0) := by
  obtain ⟨ht₀,htD,hq⟩ := window_limit hl hu hs he
  obtain ⟨hr,hj⟩ := raw_limit hl hu q hN hsize ht
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  constructor
  · have hb := (pair_profile hl hu).1
    have hgap := hr.add (hn.const_div_atTop (1:ℝ))
    rw [add_zero] at hgap
    filter_upwards [ht.eventually_const_lt (show -1 < t by linarith),
      ht.eventually_lt_const htD,hsize,hn.eventually (eventually_gt_atTop 0),
      hj.eventually_const_lt (half_lt_self hb),hgap.eventually_lt_const
        (show (q:ℝ)*smallMass 1 p-(largeMass 1 p-smallMass 1 p)*t < smallMass 1 p/2
          by linarith)] with i hlo hhi hi hp hj' hr'
    refine mem_candidates.mpr ⟨hq.le,hi,⟨hlo.le,hhi.le⟩,?_⟩
    have hpos : (0:ℝ) < J i := by
      simpa only [zero_mul] using (lt_div_iff₀ hp).mp ((half_pos hb).trans hj')
    have hj₁ : 1 ≤ J i := Nat.cast_pos.mp hpos
    have H := hr'.trans hj'
    rw [← add_div,div_lt_div_iff_of_pos_right hp] at H
    have hcut : burden p (N i) q (J i) ≤ J i-1 := by
      change ⌈raw p (N i) q (J i)⌉₊ ≤ J i-1
      rw [Nat.ceil_le,Nat.cast_sub hj₁,Nat.cast_one]
      linarith
    omega
  · intro hs'
    filter_upwards [hr.eventually_lt_const (sub_neg.mpr hs'),
      hn.eventually (eventually_gt_atTop 0)] with i hi hpos
    have hh : raw p (N i) q (J i) < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ hpos).mp hi
    apply Nat.eq_zero_of_le_zero
    change ⌈raw p (N i) q (J i)⌉₊ ≤ 0
    rw [Nat.ceil_le,Nat.cast_zero]
    exact hh.le

#print axioms raw_limit
#print axioms eventual_candidate
end
end KiwiLean.P6b.TwoPart

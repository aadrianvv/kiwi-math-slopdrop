import Mathlib.Tactic

/-! Scale bookkeeping for passing lattice boxes to the actual Euclidean
annuli of a bounded-error disk discretization. The small-ratio fallback
uses probability at most one, so no unseen uniformity at adjacent radii
is needed. -/
noncomputable section
namespace KiwiLean.R404.PolyClip

def padding (B : ℝ) : ℝ := 8*(B+1)

theorem padding_ge_eight {B:ℝ} (hB:0≤B) : 8≤padding B := by
  dsimp [padding]; linarith

structure SafeBand (B s t rin rout : ℝ) : Prop where
  enter : 1 ≤ rin
  leave : 1 ≤ rout
  ordered : rin < rout
  starts : 2*s ≤ rin-B
  step : rin+B+1 ≤ rout-B
  ends : rout+B < t/2

theorem safe_band {B s t : ℝ} (hB:0≤B) (hs:1≤s)
    (wide : 2*(padding B)^2*s ≤ t) :
    SafeBand B s t ((padding B)*s) (t/(padding B)) := by
  let k := padding B
  have k8 : 8≤k := padding_ge_eight hB
  have kp : 0<k := by linarith only [k8]
  have Bs : B ≤ B*s := le_mul_of_one_le_right hB hs
  have inner : 2*s + 2*B ≤ k*s := by
    dsimp [k,padding]
    nlinarith only [hs,hB,Bs]
  have doubled : 2*(k*s) ≤ t/k := by
    apply (le_div_iff₀ kp).2
    change 2*k^2*s ≤ t at wide
    nlinarith only [wide]
  have rout : 0<t/k := by linarith only [inner,doubled,hB,hs]
  have Bouter : B≤t/k := by linarith only [inner,doubled,hB,hs]
  have far : t/k+B<t/2 := by
    have e : (t/k)*k=t := div_mul_cancel₀ _ kp.ne'
    have hmul := mul_lt_mul_of_pos_right (show (4:ℝ)<k by linarith only [k8]) rout
    nlinarith only [e,hmul,Bouter]
  exact ⟨by linarith only [inner,hB,hs],by linarith only [inner,doubled,hB,hs],
    by linarith only [inner,doubled,hB,hs],by linarith only [inner,hB],
    by linarith only [inner,doubled,hs],far⟩

/-- Under the same bounded distortion used by the actual clipping, a
fixed-inner P4 upper yields exactly the required 5/4 power. -/
theorem four_cost {p L c k t : ℝ} (hk:0<k) (ht:0<t)
    (bound : p*(t/k)^(5/4:ℝ) ≤ L) (leq : c ≤ p) :
    c*t^(5/4:ℝ) ≤ L*k^(5/4:ℝ) := by
  have pwr := Real.rpow_pos_of_pos hk (5/4:ℝ)
  rw [Real.div_rpow ht.le hk.le] at bound
  calc c*t^(5/4:ℝ) ≤ p*t^(5/4:ℝ) := mul_le_mul_of_nonneg_right leq (by positivity)
       _ = (p*(t^(5/4:ℝ)/k^(5/4:ℝ)))*k^(5/4:ℝ) := by field_simp
       _ ≤ L*k^(5/4:ℝ) := mul_le_mul_of_nonneg_right bound pwr.le

/-- Both branches, including bounded aspect ratios, in one uniform six-arm estimate. -/
theorem six_cost {k q C s t P : ℝ} (hk:1≤k) (hq:0≤q)
    (hs:0<s) (ht:0<t) (prob:P≤1)
    (wide : 2*k^2*s≤t → P ≤ C * ((k*s)/(t/k))^q) :
    P ≤ (max 1 C)*(2*k^2)^q * (s/t)^q := by
  have kp : 0<k := zero_lt_one.trans_le hk
  have ratio : 0<s/t := div_pos hs ht
  have positive : 0 < (s/t)^q := Real.rpow_pos_of_pos ratio _
  by_cases h : 2*k^2*s≤t
  · have eq : k*s/(t/k) = k^2*(s/t) := by field_simp
    have c := wide h
    rw [eq,Real.mul_rpow (sq_nonneg _) ratio.le] at c
    have power : (k^2)^q ≤ (2*k^2)^q := Real.rpow_le_rpow (sq_nonneg _) (by nlinarith [sq_nonneg k]) hq
    calc P ≤ _ := c
         _ = (C*(k^2)^q)*(s/t)^q := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) power
           (Real.rpow_nonneg (sq_nonneg _) _) (le_trans zero_le_one (le_max_left _ _))) positive.le
  · have scale : 1 ≤ (2*k^2)*(s/t) := by
      rw [← mul_div_assoc,le_div_iff₀ ht,one_mul]; exact (lt_of_not_ge h).le
    have raised : 1 ≤ ((2*k^2)*(s/t))^q := Real.one_le_rpow scale hq
    rw [Real.mul_rpow (by positivity) ratio.le] at raised
    calc P ≤ 1 := prob
         _ ≤ _ := raised
         _ ≤ _ := by
           rw [mul_assoc]
           exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)

#print axioms safe_band
#print axioms four_cost
#print axioms six_cost
end KiwiLean.R404.PolyClip

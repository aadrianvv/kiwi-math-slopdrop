import KiwiLean.R404.TriangularOrdinaryDiskLower

/-!
# Comparing the trial box to a disk about the continuum mark

The constants are independent of the block index. Both the shift
of the center and the +2 in the box enlargement are paid for using
only a lower bound on the history scale.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398.Arm MeasureTheory Set Real
open scoped ENNReal NNReal
noncomputable section

variable {a b c C R K M D : ℝ} {x : Site} {z : PhysicalPlane}
  {p : Icc (0:ℝ) 1} {H : ℕ}

theorem Ready.annulus {s t : ℕ} (h : Ready p R K M D)
    (env : CriticalEnvelope M D) (hk : 1 ≤ K) (hs : 2 ≤ s)
    (st : s ≤ t) (tr : (t:ℝ) ≤ 2*R) :
    (siteLaw p).real {ω | OpenAnnulus ω 0 s t} ≤
      completeCoeff M D K*((s:ℝ)/(t:ℝ))^armExponent := by
  rcases le_total (critical:ℝ) (p:ℝ) with cp|pc
  · exact env.annular le_rfl cp (h.half env hk) hs st tr
  have prior : halfArm critical R M :=
    fun u hu _ => (env.prior u hu).trans (by linarith)
  exact env.annular pc le_rfl prior hs st tr

def boxCoeff (M D K : ℝ) := completeCoeff M D K * (352:ℝ)^armExponent

theorem trial_box_upper (env : CriticalEnvelope M D) (hk : 1 ≤ K)
    (ready : Ready p (b*R) K M D)
    (hR : 0 < R) (hx : dist (scaledEquilateral R x) z ≤ C/R)
    (size : 64 ≤ (H:ℝ)) (room : 1600*(H:ℝ) ≤ b*R) (hc : 8*C ≤ H) :
    (siteLaw p).real {ω | OpenBetween ω (boxAround x (8*H+2)) (locatedExterior R z b)} ≤
      boxCoeff M D K * (((H:ℝ)/(4*R))/b)^armExponent := by
  let s := 8*H + 2 + 1
  let t := ⌊b*R/4⌋₊
  have big : 0 < b*R := by linarith only [size,room]
  have hb : 0 < b := pos_of_mul_pos_left big hR.le
  have ut : (t:ℝ) ≤ b*R/4 := Nat.floor_le (by positivity)
  have lt : b*R/4 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have tp : 0 < (t:ℝ) := by linarith only [lt,size,room]
  have ss : (s:ℝ) = 8*(H:ℝ)+3 := by unfold s;push_cast;ring
  have st : s ≤ t := by
    exact_mod_cast (show (s:ℝ) ≤ t by linarith only [lt,size,ss,room])
  have init := box_into_annulus (s := 8*H+2) (t := t) (b := b) hR hx st
    (by linarith only [ut,size,room,hc]) p
  have price := ready.annulus env hk (show 2 ≤ s by unfold s;omega) st
    (by linarith only [ut,big])
  have bound : (s:ℝ)/(t:ℝ) ≤ 352 * (((H:ℝ)/(4*R))/b) := by
    rw [show (352:ℝ) * (((H:ℝ)/(4*R))/b) = 88*H/(b*R) by field_simp;norm_num]
    apply (div_le_div_iff₀ tp big).mpr
    have sb : (s:ℝ) ≤ 11*H := by linarith only [ss,size]
    have tb : b*R ≤ 8*(t:ℝ) := by linarith only [size,room,lt]
    exact (mul_le_mul sb tb big.le (by positivity)).trans (by exact le_of_eq (by ring))
  refine (init.trans price).trans ?_
  rw [boxCoeff,mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 352) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) bound
      (by norm_num [armExponent])) ((zero_le_one.trans hk).trans (completeCoeff_ge _ _ _))

def ratioCoeff (M D K c : ℝ) : ℝ≥0 := max 1 (boxCoeff M D K / diskCoeff c M).toNNReal

theorem trial_ratio (env : CriticalEnvelope M D) (hk : 1 ≤ K) (hpos : 0 < c)
    (ready : Ready p (b*R) K M D)
    (point : c/2 ≤ (10*b*R)^armExponent * euclideanArmProb p (10*b*R))
    (hR : 0 < R) (hx : dist (scaledEquilateral R x) z ≤ C/R)
    (size : 64 ≤ (H:ℝ)) (room : 1600*(H:ℝ) ≤ b*R) (hc : 8*C ≤ H) :
    siteLaw p {ω | OpenBetween ω (boxAround x (8*H+2)) (locatedExterior R z b)} ≤
      (ratioCoeff M D K c : ℝ≥0∞) * siteLaw p (locatedDiskArm R z ((H:ℝ)/(4*R)) b) := by
  let a := (H:ℝ)/(4*R)
  have hp : 0 < (H:ℝ) := by linarith only [size]
  have ha : 0 < a := by unfold a; positivity
  have hw : a*R = (H:ℝ)/4 := by unfold a; field_simp
  have ab : a < b := (mul_lt_mul_iff_left₀ hR).mp (by linarith only [size,room,hw])
  have lo := disk_lower env hk ready point hR hx ha ab
    (by linarith only [size,hw]) (by linarith only [hw,hc])
  have up := trial_box_upper env hk ready hR hx size room hc
  have cmp : boxCoeff M D K ≤ (ratioCoeff M D K c:ℝ)*diskCoeff c M := by
    apply (div_le_iff₀ (diskCoeff_pos hpos env)).mp
    exact (Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.mpr (le_max_right _ _))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]
  refine up.trans ((mul_le_mul_of_nonneg_right cmp (Real.rpow_nonneg
    (div_nonneg ha.le (ha.trans ab).le) _)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left lo (NNReal.coe_nonneg _)

end
end KiwiLean.R404.Triangular.Pivotal

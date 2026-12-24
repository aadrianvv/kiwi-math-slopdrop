import KiwiLean.R404.Dec23GPSLocalCylinders
import KiwiLean.R404.Dec23GPSCenteredRiskCore

/-! Every annular factor in the three-zone recurrence has the same
two-field law after translation of its *actual* lattice center. The
microscopic (single-hex) event is dominated by the first dyadic annulus
at radius one rather than identified with an annulus that reads its center. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem wildcard_shift (x i : Site) (s t : ℕ) (u a : Config) :
    wildcard (x+i) s t u a ↔ wildcard i s t (shiftConfig x u) (shiftConfig x a) := by
  have move (d j : Site) (w b : Config) : wildcard (d+j) s t w b →
      wildcard j s t (shiftConfig d w) (shiftConfig d b) := by
    rintro ⟨v,allow,arm⟩
    refine ⟨shiftConfig d v,fun z out diff=>allow (d+z) ?_ diff,(physical_shift d j t v).mp arm⟩
    intro h;apply out;change latticeDist j z≤s;change latticeDist (d+j) (d+z)≤s at h
    rwa [latticeDist_add_left] at h
  have undo (b : Config) : shiftConfig (-x) (shiftConfig x b)=b := by
    funext j;change b (x+(-x+j))=b j;rw [add_neg_cancel_left]
  refine ⟨move x i u a,fun h => ?_⟩
  have f:=move (-x) (x+i) (shiftConfig x u) (shiftConfig x a)
  rw [neg_add_cancel_left,undo,undo] at f
  exact f h

def raw (p q : Bias) (s t : ℕ) := ((siteLaw p).prod (siteLaw q)).real (armZone 0 s t)
def dyadic (p q : Bias) (i j : ℕ) := raw p q (2^i) (2^j)
def normalized (a : ℝ) (p q : Bias) (i j : ℕ) := max 1 (a^j/a^i*dyadic p q i j)

theorem armZone_price (p q : Bias) (x : Site) (s t : ℕ) :
    ((siteLaw p).prod (siteLaw q)).real (armZone x s t)=raw p q s t := by
  let f:=Prod.map (shiftConfig x) (shiftConfig x)
  have pres:=(measurePreserving_shiftConfig p x).prod (measurePreserving_shiftConfig q x)
  have pre : armZone x s t=f ⁻¹' armZone 0 s t := by
    ext z;change wildcard x s t z.1 z.2 ↔ wildcard 0 s t (shiftConfig x z.1) (shiftConfig x z.2)
    simpa only [add_zero] using wildcard_shift x 0 s t z.1 z.2
  have M : MeasurableSet (armZone 0 s t):=wildcard_meas 0 s t
  rw [pre];change _= ((siteLaw p).prod (siteLaw q)).real (armZone 0 s t)
  change MeasurePreserving f ((siteLaw p).prod (siteLaw q)) ((siteLaw p).prod (siteLaw q)) at pres
  rw [←map_measureReal_apply pres.measurable M,pres.map_eq]

theorem raw_center (p q : Bias) (x : Site) (h : ℕ) (pos : 1≤h) :
    ((siteLaw p).prod (siteLaw q)).real (armZone x 0 h)≤raw p q 1 h := by
  rw [armZone_price];apply measureReal_mono
  · exact fun _ => wildcard_crop (by decide : 0≤1) pos le_rfl
  · exact measure_ne_top _ _

theorem dyadic_bound (a : ℝ) (p q : Bias) (ha : 0<a) (i j : ℕ) :
    dyadic p q i j≤(a^i/a^j)*normalized a p q i j := by
  have h:=le_max_right (1:ℝ) (a^j/a^i*dyadic p q i j)
  calc dyadic p q i j=(a^i/a^j)*(a^j/a^i*dyadic p q i j) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem normalized_short (a : ℝ) (ha : 1≤a) (p q : Bias) {i j : ℕ} (near : j≤ i+5) :
    normalized a p q i j≤a^5 := by
  have ap : 0<a := zero_lt_one.trans_le ha
  have lo : 1≤a^5 := one_le_pow₀ ha
  have bound : dyadic p q i j≤1 := measureReal_le_one
  have pw := pow_le_pow_right₀ ha near
  rw [pow_add] at pw
  refine max_le lo ((mul_le_mul_of_nonneg_left bound (show 0≤a^j/a^i by positivity)).trans ?_)
  rw [mul_one,div_le_iff₀ (pow_pos ap i),mul_comm]
  exact pw

#print axioms armZone_price
#print axioms dyadic_bound
end KiwiLean.R404.Triangular.GPSLocal

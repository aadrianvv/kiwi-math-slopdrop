import KiwiLean.P5e.ConeWindow
import KiwiLean.P5e.ConeEncoding
import KiwiLean.P5e.ConeLimit
import KiwiLean.P5e.RestartHit

/-! Exact identification of the unit-window complex process with the
translated stopped infinite path. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Restart Real
open scoped NNReal ENNReal
noncomputable section

def slope (T : ℝ≥0) (H : ℝ) : ℂ := ⟨-√(T:ℝ)/H,√(T:ℝ)/H⟩

def windowTrack (T : ℝ≥0) (H : ℝ) (x : Path) :=
  track (2/H) (slope T H) (observe T x)

theorem identify {T : ℝ≥0} (ht : 0 < T) {H : ℝ} (hh : 0 < H)
    {x : Path} (hx : x 0 = 0) (t : ↥unitInterval) :
    windowTrack T H x t = encode H (x (T * time t)) := by
  have he : observe T x 0 = 0 := by
    change project axes (normWindow T x) ((0:↥unitInterval):ℝ) = _
    rw [point_eq,normWindow_apply,time_zero,mul_zero,hx,smul_zero,map_zero]
  unfold windowTrack track
  rw [he,sub_zero]
  change ((2/H:ℝ):ℂ) + slope T H * point (project axes (normWindow T x) t) = _
  rw [point_eq,normWindow_apply,map_smul]
  let w := x (T * time t)
  have hp : 0 < (T:ℝ) := ht
  change _ + slope T H * point ((√(T:ℝ))⁻¹ • (w 0,w 1)) = encode H w
  apply Complex.ext <;> simp [encode,slope,point] <;> field_simp <;> ring

theorem reached {T : ℝ≥0} (ht : 0 < T) {a R : ℝ} (hr : 0 < R)
    (ha : ∀ z ∈ landing, a ≤ margin z) {x : Path} (hx : x 0 = 0)
    (hl : Lands (windowTrack T (4*R) x)) :
    hit (near (2*a) R) x < entrance x := by
  have hp : 0 < 4*R := by positivity
  obtain ⟨t,ht',hz,hm⟩ := hl
  let u : ↥unitInterval := ⟨t,ht'⟩
  have he : windowTrack T (4*R) x t = encode (4*R) (x (T*time u)) := identify ht hp hx u
  rw [he] at hz
  refine lt_of_le_of_lt (hit_le (near_of_landing hr ha _ hz)) ?_
  by_contra! h
  obtain ⟨s,hs,hy⟩ := (hit_le_iff Q_closed x (T*time u)).mp h
  have hs' : s/T ≤ time u := by rw [div_le_iff₀ ht,mul_comm]; exact hs
  have hs'' : (s/T:ℝ≥0) ≤ 1 := hs'.trans (show time u ≤ 1 from ht'.2)
  let v : ↥unitInterval := ⟨(s/T:ℝ≥0),(s/T).property,hs''⟩
  have hv := hm v ⟨v.property.1,hs'⟩
  rw [identify ht hp hx v,show T * time v = s from mul_div_cancel₀ _ ht.ne',
    margin_iff hp] at hv
  exact hv hy

theorem survived {T : ℝ≥0} (ht : 0 < T) {H : ℝ} (hh : 0 < H)
    {x : Path} (hx : x 0 = 0) (hτ : (T:ℝ≥0∞) < entrance x)
    (hn : ¬ Escapes (windowTrack T H x)) {s : ℝ≥0} (hs : s ≤ T) :
    ‖axes (x s - 1)‖ ≤ H/2 := by
  let t : ↥unitInterval := ⟨(s/T:ℝ≥0),(s/T).property,(div_le_one ht).mpr hs⟩
  have he : T * time t = s := mul_div_cancel₀ _ ht.ne'
  have hu : ‖encode H (x s)‖ ≤ 1/2 := by
    by_contra! hw
    apply hn
    refine ⟨t,t.property,by rwa [identify ht hh hx t,he],?_⟩
    intro u hu
    let v : ↥unitInterval := ⟨u,hu.1,hu.2.trans t.property.2⟩
    change 0 < margin (windowTrack T H x v)
    rw [identify ht hh hx v,margin_iff hh]
    intro hv
    have hl : T * time v ≤ T := mul_le_of_le_one_right ht.le v.property.2
    exact hτ.not_ge ((hit_le (F := Q) hv).trans (ENNReal.coe_le_coe.mpr hl))
  exact (norm_encode hh _).trans ((mul_le_mul_of_nonneg_left hu hh.le).trans_eq (by ring))

#print axioms reached
#print axioms survived
end
end KiwiLean.P5e.Wedge
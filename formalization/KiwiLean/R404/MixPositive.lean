import KiwiLean.R404.MixLaw

/-! # Uniform lower mixing for positive-mass cylinder tests -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

theorem scale_lower {x y z a C δ : ℝ} (dp : 0 < δ) (yp : 0 < y)
    (val : 2*δ*C = ε) (gap : x*y ≤ C*z) (cut : ε*z ≤ a*y) :
    δ*x ≤ max (a - δ*x) 0 := by
  apply le_max_of_le_left
  apply le_of_mul_le_mul_right _ yp
  have cmp := mul_le_mul_of_nonneg_left gap (show 0 ≤ 2*δ by positivity)
  rw [← mul_assoc _ C, val] at cmp
  linarith only [cmp,cut]

variable {K : ℝ} {N : ℕ} (H : Rates K N)
include H

theorem positive_bridge (charts : DomainCharts) (ep : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ s t : ℕ, s ≤ R → 32*R < t →
      ∀ {E F : Set Config}, ReadsColors (boxAround 0 R) E → Remote (32*R) F →
      ε ≤ law 0 t E → ε ≤ law s t F → c ≤ law 0 t (E ∩ F) := by
  let C := K^3 * 33^(5/4:ℝ)
  let δ := ε / (2*C)
  have kp := zero_lt_one.trans_le H.k1
  have cp : 0 < C := by unfold C;positivity
  have dp : 0 < δ := by unfold δ;positivity
  have val : 2*δ*C = ε := by unfold δ;field_simp
  obtain ⟨A,ap,bridge⟩ := lower_bridge charts dp
  refine ⟨δ^2/A,by positivity,?_⟩
  filter_upwards [bridge,eventually_ge_atTop N] with R pay nr
  intro s t sr rt E F er fr e f
  obtain ⟨S,fin,read,out⟩ := fr
  have np := H.np
  have rp : 1 ≤ R := by omega
  have nt : N ≤ t := by omega
  have high := pay t rt.le er fin read (fun x hx => (out x hx).le)
  have left := scale_lower dp (H.positive nt (show 4*R < t by omega)) val
    (H.gap nt (show 0 < R by omega) (by omega) (by omega) (n:=4*R) (by omega))
    (((le_div_iff₀ (H.positive nt (by omega : 0 < t))).mp e).trans
      (joint_left (by omega) (by omega) (by omega) (fun {_ _} h => er (h.mono fun _ hx =>
        Nat.le_trans hx (show R ≤ 4*R by omega)))))
  have ff := joint_right (show s ≤ 8*R by omega) (by omega) (show 8*R ≤ t by omega) fin read
    (fun x hx => by have := out x hx;omega)
  rw [mul_comm] at ff
  have bb := H.gap nt (show s < 8*R by omega) (show 8*R ≤ 32*R by omega) (by omega) rt
  rw [mul_comm] at bb
  have right := scale_lower dp (H.positive (by omega) (show s < 8*R by omega)) val bb
    (((le_div_iff₀ (H.positive nt (by omega : s < t))).mp f).trans ff)
  have lower := (mul_le_mul left right
    (mul_nonneg dp.le (ch_nn ..)) (le_max_right ..)).trans high
  have cover := (split_charge (Nat.zero_le R) rp (by omega : R ≤ t)).trans
    (mul_le_mul_of_nonneg_left (charge_mono (by omega) (show R ≤ 32*R by omega)) (ch_nn ..))
  apply (le_div_iff₀ (H.positive nt (by omega : 0 < t))).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ ap,mul_comm _ A]
  exact ((mul_le_mul_of_nonneg_left cover (sq_nonneg δ)).trans_eq (by ring)).trans lower

#print axioms positive_bridge
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge

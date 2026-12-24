import KiwiLean.R404.MixDiskNormalize

/-! # The uniform exterior comparison for Euclidean disk exits -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {R : ℝ} {w u v : Config} {r b s t : ℕ}
open scoped Topology
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem univ_remote (r : ℕ) : Remote r univ :=
  ⟨∅,finite_empty,fun {_ _} _ => iff_of_true trivial trivial,fun _ h => h.elim⟩

theorem disk_mixing {d ε : ℝ} (dp : 0 < d)
    (order : PowerOrder (fun R => Clock.weight (diskExit R)) d)
    (charts : DomainCharts) (ep : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ s : ℕ in atTop, ∀ (R : ℝ) (t : ℕ),
      2*(t:ℝ) < R → R ≤ 5*t → D*s < t →
      ∀ {E : Set Config}, Remote (D*s) E → |diskLaw R 0 E - diskLaw R s E| < ε := by
  obtain ⟨K,N,H⟩ := rates dp order
  obtain ⟨L,lp,five⟩ := Five.five_price dp order
  let c := 1/(K^2 * 10^(5/4:ℝ))
  let δ := c*ε/4
  have kp := zero_lt_one.trans_le H.k1
  have cp : 0 < c := by unfold c;positivity
  have small : 0 < δ := by unfold δ;positivity
  obtain ⟨B,bp,good⟩ := choose_gap H lp (five 0) small
  obtain ⟨C,hc,mix⟩ := square_mixing dp order charts small
  let D := B*(2*C)
  have pd : 1 ≤ D := Nat.mul_pos (by omega) (by omega)
  refine ⟨D,pd,?_⟩
  filter_upwards [mix,eventually_ge_atTop N] with s compare ns
  intro R t near high far E e
  have rp : 0 ≤ R := by linarith only [near,Nat.cast_nonneg (α:=ℝ) t]
  have sp := H.np.trans ns
  let r := 2*C*s
  have sr : s < r := by
    have := Nat.le_mul_of_pos_left s hc
    unfold r;rw [mul_assoc];omega
  have rb : r+1 < B*r := by have := Nat.mul_le_mul_right r bp;omega
  have bt : B*r < t := by unfold r;rw [← mul_assoc];exact far
  have nt : N ≤ t := by omega
  have left := H.positive nt (by omega : 0 < t)
  have right := H.positive nt (by omega : s < t)
  have step (F : Set Config) (rem : Remote (D*s) F) :
      |diskProbe R 0 t F - diskProbe R s t F| < δ+δ := by
    have a := disk_approx (by omega : 0 < r) rb bt near left (good (by omega) bt nt) F
    have b := disk_approx sr rb bt near right (good sr bt nt) F
    have low : C*s ≤ r := by unfold r;rw [mul_assoc];omega
    have flow : C*s ≤ D*s := by unfold D;rw [mul_assoc];exact low.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h := abs_lt.mp (compare t (by omega)
      (((annulus_remote rp r).mono low).inter (rem.mono flow)))
    exact abs_lt.mpr ⟨by linarith only [a.2,b.1,h.1],by linarith only [a.1,b.2,h.2]⟩
  apply probe_transfer cp _ left right (disk_floor H nt rp high) (step E e) (step univ (univ_remote _))
  unfold δ;linarith

#print axioms disk_mixing
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge

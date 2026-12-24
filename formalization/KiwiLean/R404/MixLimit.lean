import KiwiLean.R404.MixAmplification

/-! # Uniform loss of memory of the microscopic start for four alternating arms

Given an exterior observation in any finite window, the critical law
conditioned on four arms to a fixed square is approximated by the
ordinary wildcard annulus law. The observation can be arbitrary on
the outside, even when it reads all the way up to the terminal square. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}
open scoped Topology

theorem square_mixing {d : ℝ} (dp : 0 < d)
    (order : PowerOrder (fun R => Clock.weight (diskExit R)) d)
    (charts : DomainCharts) (ep : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ t : ℕ, C*s < t →
      ∀ {E : Set Config}, Remote (C*s) E → |law 0 t E - law s t E| < ε := by
  obtain ⟨K,N,H⟩ := rates dp order
  obtain ⟨L,lp,five⟩ := Five.five_price dp order
  obtain ⟨θ,M,A,p,ap,step⟩ := amplify H lp (five 0) charts ep
  obtain ⟨k,large⟩ := exists_nat_gt (1/θ)
  have size := (div_lt_iff₀ p).mp large
  let C := A^k * 2
  have cp : 1 ≤ C := Nat.mul_pos (pow_pos ap _) (by decide)
  refine ⟨C,cp,?_⟩
  filter_upwards [eventually_ge_atTop (M+N+1)] with s lo
  intro t st E e
  have ss : s < t := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ cp) st
  have one (F : Set Config) (f : Remote (C*s) F) : bias s t F < ε := by
    by_contra! h
    have big : A^k*(2*s) < t := by rw [← mul_assoc];exact st
    have away : Remote (A^k*(2*s)) F := by rw [← mul_assoc];exact f
    obtain ⟨V,_,gain⟩ := amplified p ap @step k (by omega) (by omega : s < 2*s) big away h
    have top : bias s t V ≤ 1 := sub_le_self _ (law_nn ..) |>.trans (law_le ..)
    linarith only [gain,h,size,top,ep]
  apply abs_lt.mpr
  refine ⟨?_,one E e⟩
  have inv := one Eᶜ e.compl
  unfold bias at inv
  rw [law_compl _ e.meas (H.positive (by omega) (by omega : 0 < t)),
    law_compl _ e.meas (H.positive (by omega) ss)] at inv
  linarith only [inv]

theorem mesh_mixing {d : ℝ} (dp : 0 < d)
    (order : PowerOrder (fun R => Clock.weight (diskExit R)) d)
    (charts : DomainCharts) {δ : ℝ} (pos : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ t : ℕ, ⌊δ*R⌋₊ < t →
      ∀ {E : Set Config}, Remote ⌊δ*R⌋₊ E →
        |law 0 t E - law ⌊η*R⌋₊ t E| < ε := by
  obtain ⟨C,cp,ok⟩ := square_mixing dp order charts ep
  have p : 0 < (C:ℝ) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < δ/C by positivity)).filter_mono nhdsWithin_le_nhds]
    with η hp tiny
  have up : 0 < η := hp
  have lim : Tendsto (fun R : ℝ => ⌊η*R⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_const_mul_atTop_of_pos up).mpr tendsto_id)
  filter_upwards [lim.eventually ok,eventually_gt_atTop (0:ℝ)] with R test rp
  intro t large E e
  have scale : C*⌊η*R⌋₊ ≤ ⌊δ*R⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ η*R)) p.le).trans
    rw [← mul_assoc,mul_comm (C:ℝ)]
    exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ p).mp tiny).le rp.le
  exact test t (scale.trans_lt large) (e.mono scale)

#print axioms square_mixing
#print axioms mesh_mixing
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge

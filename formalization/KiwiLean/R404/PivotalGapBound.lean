import KiwiLean.R404.PivotalGapPrice
import KiwiLean.R404.PivotalComparisonWindow

/-! # A power gain at narrow angles

The ring cutoff and the tile mesh can be larger than the angular
cutoff in the scan. Use the smallest of the three exponents, losing
only a fixed factor in the power gain. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open ArmMenger Pivotal
open scoped Topology

theorem gap_bound {q : ℝ} (qp : 0 < q) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ Q : Quad, MarkedQuad Q →
      radius Q.sites = R → ¬separated q Q → ∀ t : ℕ, 12 < t →
      2*(t:ℝ)+1 ≤ legRatio * R →
      price Q ≤ K * Clock.weight (Clock.diskExit ((t:ℝ)/2)) * R^(-κ) := by
  obtain ⟨A,β,L,p,_,bp,pp,gap,rings⟩ := ringGap
  let r := min q (min (β/2) (holder/2))
  have rp : 0 < r := lt_min qp (lt_min (half_pos bp) (half_pos holder_pos))
  have rq : r ≤ q := min_le_left _ _
  have rb : r < β := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self bp)
  have rh : r < holder := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self holder_pos)
  obtain ⟨C,cp,phase⟩ := phase_disk
  have gp := ringExponent_pos pp gap
  refine ⟨r*ringExponent p,C*128^(2*ringExponent p),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop L,
    powers (a := A) (neg_lt_neg rb) (by norm_num : (0:ℝ) < 4),
    powers (a := tileConstant) (neg_lt_neg rh) zero_lt_one,
    (tendsto_rpow_neg_atTop rp).eventually_lt_const (by norm_num : (0:ℝ) < 1/10000)]
    with R one high level mesh tiny
  intro Q marked eq bad t tp room
  have narrow : ¬separated r Q := fun yes => bad (separated_mono rq (eq ▸ one) yes)
  obtain ⟨V,dom,D,z,tip,tag,rfl⟩ := marked
  change radius V = R at eq
  subst R
  rw [one_mul] at mesh
  have pos := D.toDiskMap.pos
  have ep : 0 < radius V^(-r) := by positivity
  have diam : D.Mesh (radius V^(-r)) :=
    fun x hx u hu v hv => (D.toDiskMap.power_mesh x hx u hu v hv).trans mesh
  have block (E : Pointed V) : Blocked V E.coord (4*radius V^(-r)) (√(radius V^(-r))) p := by
    intro u le hi
    apply rings _ dom E high u (level.trans le)
    exact hi.trans (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [tiny]⟩)
  apply (gap_penalty dom tip tag (show 1 ≤ t by omega) room diam ep tiny.le narrow pp gap block).trans
  refine (mul_le_mul_of_nonneg_right (phase t tp) (by positivity)).trans_eq ?_
  rw [← rpow_mul pos.le,neg_mul]
  ring

theorem narrow_power {q : ℝ} (qp : 0 < q) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ᶠ R : ℝ in atTop, ∀ Q : Quad, MarkedQuad Q →
      radius Q.sites = R → ¬separated q Q →
      price Q ≤ K * Clock.weight (Clock.diskExit (R/1000000000)) * R^(-κ) := by
  obtain ⟨κ,K,kp,Kp,ready⟩ := gap_bound qp
  refine ⟨κ,K,kp,Kp,?_⟩
  filter_upwards [ready,eventually_ge_atTop (10000000000:ℝ)] with R le big
  intro Q marked eq bad
  let t := ⌈2*(R/1000000000)⌉₊
  have low : 2*(R/1000000000) ≤ t := Nat.le_ceil _
  have hi : (t:ℝ) < 2*(R/1000000000)+1 := Nat.ceil_lt_add_one (by linarith)
  have tp : 12 < t := by exact_mod_cast (show (12:ℝ) < t by linarith)
  have room : 2*(t:ℝ)+1 ≤ legRatio * R := by unfold legRatio;linarith
  have sub : Clock.diskExit ((t:ℝ)/2) ⊆ Clock.diskExit (R/1000000000) :=
    fun _ h => (show R/1000000000 ≤ (t:ℝ)/2 by linarith only [low]).trans h
  have rp : 0 < R := by linarith
  exact (le Q marked eq bad t tp room).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Clock.weight_mono sub) Kp.le) (by positivity))

#print axioms narrow_power
end KiwiLean.R404.Triangular.PivotalAngle

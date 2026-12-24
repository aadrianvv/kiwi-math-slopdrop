import KiwiLean.R404.PivotalRegular
import KiwiLean.R404.PivotalCorePrice
import KiwiLean.R398.KSMarkedCardy
import KiwiLean.R398.ArmDisk

/-! # A positive lower bound at exponent 5/4 for a single pivotal hexagon

Apply the marked angular comparison on a larger disk and restrict the
four resulting arms at a physical scale proportional to the requested
one. The only parameter of the theorem is the qualitative existence
of normalized disk charts for the finite hole-free tile domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem disk_lower (charts : DomainCharts) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      c ≤ Clock.weight (Clock.diskExit R) * R^(5/4:ℝ) := by
  obtain ⟨l,lp,reg⟩ := regular_price charts markedCardy
  obtain ⟨L,large⟩ := eventually_atTop.mp reg
  obtain ⟨C,cp,upper⟩ := pivotal_disk
  refine ⟨l * (8193:ℝ)^(-(5/4:ℝ)) / C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (12:ℝ),eventually_ge_atTop L] with R r12 rL
  have rp : 0 < R := by linarith
  have dom := disk_domain (by positivity : 0 ≤ 8192*R)
  obtain ⟨lo,hi⟩ := radius_disk (by linarith : 1 < 8192*R)
  obtain ⟨Q,marked,eq,cost⟩ := large _ (by linarith only [lo,rL,r12] :
    L ≤ radius (disk (8192*R))) _ dom rfl
  let t := ⌈2*R⌉₊
  have left : 2*R ≤ t := Nat.le_ceil _
  have right : (t:ℝ) < 2*R+1 := Nat.ceil_lt_add_one (by positivity)
  have late : 12 < t := by exact_mod_cast (show (12:ℝ) < t by linarith)
  have room : 2*(t:ℝ)+1 ≤ radius Q.sites/1024 := by
    rw [eq];linarith only [lo,right,r12]
  have sub : Clock.diskExit ((t:ℝ)/2) ⊆ Clock.diskExit R :=
    fun _ far => (show R ≤ (t:ℝ)/2 by linarith only [left]).trans far
  have scale : (8193*R)^(-(5/4:ℝ)) ≤ radius (disk (8192*R)) ^ (-(5/4:ℝ)) :=
    rpow_le_rpow_of_nonpos (by linarith only [r12,lo]) (by linarith only [r12,hi]) (by norm_num)
  have le := (mul_le_mul_of_nonneg_left scale lp.le).trans (cost.trans
    ((upper Q marked t late room).trans (mul_le_mul_of_nonneg_left (Clock.weight_mono sub) cp.le)))
  rw [mul_rpow (by norm_num) rp.le,rpow_neg rp.le,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at le
  rw [div_le_iff₀ cp]
  convert le using 1
  ring

#print axioms disk_lower
end KiwiLean.R404.Triangular.PivotalAngle

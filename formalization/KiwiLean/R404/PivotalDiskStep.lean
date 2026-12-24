import KiwiLean.R404.PivotalLanded
import KiwiLean.R404.PivotalBootstrap
import KiwiLean.R404.GateSharp

/-! # A contractive disk estimate above a fixed scale

Partition the four-arm event according to a distant cut. The
exceptional cut is independent of the inner disk and can have
arbitrarily small probability. On every other cut only a bounded
number of marked pivotal events are needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open Clock Nolin.Gates Shore
open scoped Topology

theorem disk_step (charts : DomainCharts) {ξ : ℝ} (xp : 0 < ξ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, L ≤ M → diskCap s M →
      Clock.weight (diskExit (40*(s:ℝ))) ≤ 2*ξ*M*(s:ℝ)^(-(5/4:ℝ)) := by
  obtain ⟨n,np,ready⟩ := unsafe_price xp
  obtain ⟨T,fromT⟩ := eventually_atTop.mp ready
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let A := (1000*(n:ℝ))^4
  have ap : 0 < A := by unfold A;positivity
  have ep := div_pos xp ap
  obtain ⟨N,L,_,lp,upper⟩ := pivotal_small charts ep
  refine ⟨L,lp,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (32*n+4),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with s good big ns
  intro M lm cap
  let R := 8*s
  have sp : 4 ≤ s := by omega
  have ps : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have size : 8 ≤ R := by unfold R;omega
  have scale : (R:ℝ) = 8*(s:ℝ) := by simp [R]
  have mp := lp.trans_le lm
  obtain ⟨r,mesh,small⟩ := fromT R (by unfold R;omega)
  have off : Disjoint (boxAround 0 (3*s)) (Shore.band R) := by
    apply Set.disjoint_left.mpr
    intro x h g
    have u : latticeDist 0 x ≤ 3*s := h
    have := g.1
    unfold R at *
    omega
  have pay := (measureReal_mono (μ:=siteLaw critical)
    (spaced_safe sp (le_refl R) (by unfold R;omega) mesh)).trans (measureReal_union_le ..)
  rw [Pivotal.measureReal_inter_of_reads critical (finite_boxAround 0 (3*s)) (band_finite R)
    off (inner_reads s sp) (unsafe_reads mesh)] at pay
  have bad := mul_le_mul (cap s ps le_rfl) small measureReal_nonneg (by positivity)
  have hm : 32 ≤ R/n := (Nat.le_div_iff_mul_le (by omega)).mpr (by unfold R;omega)
  have hi : R < R/n*n+n := by
    have := Nat.mod_add_div R n
    rw [mul_comm n] at this
    have := Nat.mod_lt R (by omega : 0 < n)
    omega
  have room : diskCap (3*(R:ℝ)/1000000000) M := by
    intro t tp le
    exact cap t tp (by linarith only [le,scale,ps])
  have step (Q : Quad) (marked : MarkedQuad Q) (eq : Q.sites = boxAround 0 R) :
      price Q ≤ ξ/A*M*(s:ℝ)^(-(5/4:ℝ)) := by
    obtain ⟨bot,top⟩ := radius_box size
    rw [← eq] at bot top
    have low : (s:ℝ) ≤ radius Q.sites := by linarith only [ps,bot,scale]
    exact (upper _ M lm room Q marked (ns.trans low) top).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ps low (by norm_num)) (by positivity))
  have ok := spaced_price charts np hm (Nat.div_mul_le_self R n) hi (by positivity) step
  refine pay.trans ((add_le_add ok bad).trans_eq ?_)
  change A * (ξ/A*M*(s:ℝ)^(-(5/4:ℝ))) + _ = _
  field_simp
  ring

#print axioms disk_step
end KiwiLean.R404.Triangular.PivotalAngle

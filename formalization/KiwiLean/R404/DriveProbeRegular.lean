import KiwiLean.R404.DriveProbeVote

/-! Weak convergence determines the price of an actual hit
as soon as a vanishing enlargement changes its probability by
a vanishing amount. The same exceptional event controls the error. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square

local notation "crit" => siteLaw critical

def Robust (K : Set ℂ) (j : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ n in atTop, (crit).real (nearHit K a (j n) \ hit K (j n)) ≤ ε

theorem Probe.price {K : Set ℂ} (h : Probe K) {j : ℕ → ℕ}
    (large : Tendsto j atTop atTop) (robust : Robust K j) :
    ∃ L, Tendsto (fun n => (crit).real (hit K (j n))) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have pos : 0 < ε/4 := by positivity
  obtain ⟨a,ap,cost⟩ := robust _ pos
  obtain ⟨δ,p,far⟩ := h.far_positive ap
  obtain ⟨L,lim⟩ := h.vote_limit p
  let v := fun n => ∫ ω, vote δ (margin K (j n) ω) ∂crit
  have good : ∀ᶠ n in atTop, |v n - (crit).real (hit K (j n))| ≤ ε/4 := by
    filter_upwards [cost,large.eventually far,large.eventually h.hit_zero]
      with n fee low zero
    let H := hit K (j n)
    let W := nearHit K a (j n)
    let f := fun ω => vote δ (margin K (j n) ω)
    let g := H.indicator (fun _ => (1:ℝ))
    have mf : Measurable f := finite_local_measurable (domain (j n)).1 (fun ω ν he => by
      simp only [f,margin,core_local he])
    have mH : MeasurableSet H := hit_measurable _ _
    have mg : Measurable g := measurable_const.indicator mH
    have fg (ω) : g ω ∈ Icc (0:ℝ) 1 := by by_cases hw : ω ∈ H <;> simp [g,hw]
    have same (ω) (out : ω ∉ W \ H) : |f ω - g ω| ≤ 0 := by
      by_cases hw : ω ∈ H
      · simp [f,g,hw,zero ω hw,vote]
      have miss : ω ∉ W := fun x => out ⟨x,hw⟩
      have rat := (one_le_div p).mpr (low ω miss)
      simp [f,g,hw,vote,min_eq_left rat]
    have cmp := bounded_mean mf mg (fun _ => vote_unit p (clearance_unit _ _).1) fg
      ((near_measurable K a (j n)).diff mH) le_rfl same
    unfold g at cmp
    rw [integral_indicator mH,setIntegral_const,smul_eq_mul,mul_one,zero_add] at cmp
    exact cmp.trans fee
  have vg : CauchySeq v := (lim.comp large).cauchySeq
  obtain ⟨A,bound⟩ := Metric.cauchySeq_iff.mp vg _ pos
  obtain ⟨B,hB⟩ := eventually_atTop.mp good
  refine ⟨max A B,?_⟩
  intro m hm n hn
  obtain ⟨a₁,a₂⟩ := max_le_iff.mp hm
  obtain ⟨b₁,b₂⟩ := max_le_iff.mp hn
  have diff := bound m a₁ n b₁
  rw [Real.dist_eq,abs_lt] at diff ⊢
  obtain ⟨lm,um⟩ := abs_le.mp (hB m a₂)
  obtain ⟨ln,un⟩ := abs_le.mp (hB n b₂)
  constructor <;> linarith only [lm,um,ln,un,diff.1,diff.2,ep]

#print axioms Probe.price

end Rhombus

end
end KiwiLean.R404.Triangular.Drive

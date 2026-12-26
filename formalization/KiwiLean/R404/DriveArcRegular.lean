import KiwiLean.R404.DriveArcVote

/-! Vanishing enlargement cost transfers the weak law to actual
arc contacts with a probe on any growing subsequence of scales. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

local notation "crit" => siteLaw critical

def Robust (W : ℕ → Set Site) (K : Set ℂ) (j : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ n in atTop, (crit).real (near W K a (j n) \ hit W K (j n)) ≤ ε

theorem observable (n : ℕ) (W : ℕ → Set Site) (Q : Site → Prop) :
    MeasurableSet {ω | ∃ x ∈ future (sites n) (W n) ω, Q x} := by
  apply local_set (n:=n)
  intro ω ν he
  have eq : openSites ω ∩ sites n = openSites ν ∩ sites n := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).symm.trans h.1,h.2⟩,
      fun h => ⟨(he x h.2).trans h.1,h.2⟩⟩
  simp only [Set.mem_ofPred_eq,future,eq]


variable {W : ℕ → Set Site} {K : Set ℂ} {D : ∀ n, Pointed (sites n)}
    {x : ℕ → ℝ} {u : ℂ} {w : ℝ} (h : Probe K)
    (eq : ∀ n, (D n).toDiskMap = charts n)
    (dir : Tendsto (fun n => (D n).d) atTop (𝓝 u))
    (lim : Tendsto x atTop (𝓝 w)) (paint : ∀ᶠ n in atTop, Painting (D n) (W n) (x n))
include h eq dir lim paint

theorem price {j : ℕ → ℕ} (large : Tendsto j atTop atTop) (robust : Robust W K j) :
    ∃ L, Tendsto (fun n => (crit).real (hit W K (j n))) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have pos : 0 < ε/4 := by positivity
  have sep := paint.mono fun _ i => i.separate
  obtain ⟨a,ap,cost⟩ := robust _ pos
  obtain ⟨δ,p,far⟩ := far_positive h sep ap
  obtain ⟨L,limit⟩ := vote_limit h eq dir lim paint p
  let v := fun n => ∫ ω, vote δ (gap W K (j n) ω) ∂crit
  have good : ∀ᶠ n in atTop, |v n - (crit).real (hit W K (j n))| ≤ ε/4 := by
    filter_upwards [cost,large.eventually far,large.eventually (hit_zero h sep)]
      with n fee low zero
    let H := hit W K (j n)
    let S := near W K a (j n)
    let f := fun ω => vote δ (gap W K (j n) ω)
    let g := H.indicator (fun _ => (1:ℝ))
    have mf : Measurable f := finite_local_measurable (domain (j n)).1 (fun ω ν he => by
      simp only [f,gap,Shadow.region_local (W:=W (j n)) ω ν he])
    have mH : MeasurableSet H := observable _ _ _
    have mS : MeasurableSet S := observable _ _ _
    have mg : Measurable g := measurable_const.indicator mH
    have fg (ω) : g ω ∈ Icc (0:ℝ) 1 := by by_cases hw : ω ∈ H <;> simp [g,hw]
    have same (ω) (out : ω ∉ S \ H) : |f ω - g ω| ≤ 0 := by
      by_cases hw : ω ∈ H
      · simp [f,g,hw,zero ω hw,vote]
      have miss : ω ∉ S := fun x => out ⟨x,hw⟩
      have rat := (one_le_div p).mpr (low ω miss)
      simp [f,g,hw,vote,min_eq_left rat]
    have cmp := bounded_mean mf mg (fun _ => vote_unit p (clearance_unit _ _).1) fg
      (mS.diff mH) le_rfl same
    unfold g at cmp
    rw [integral_indicator mH,setIntegral_const,smul_eq_mul,mul_one,zero_add] at cmp
    exact cmp.trans fee
  have vg : CauchySeq v := (limit.comp large).cauchySeq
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

#print axioms price

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive

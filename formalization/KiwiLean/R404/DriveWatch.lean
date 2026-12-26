import KiwiLean.R404.DriveFresh

/-! Past events in a physical exploration. Even if a position is
reachable by multiple histories, restricting its cell to a past
event leaves the remaining sites fresh. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

def Past (j : ℕ) (E : Set Config) : Prop :=
  ∀ ω ν : Config, (∀ k ≤ j, P.stage k ω = P.stage k ν) → (ω ∈ E ↔ ν ∈ E)

theorem past_measurable (fin : U.Finite) {j : ℕ} {E : Set Config} (h : Past P j E) :
    MeasurableSet E := by
  let f := fun ω => decide (ω ∈ E)
  have m : Measurable f := finite_local_measurable fin fun ω ν same => by
    simp only [f,h ω ν (fun k _ => P.locality k ω ν same)]
  rw [show E = f ⁻¹' {true} by ext;simp [f]]
  exact (measurableSet_singleton true).preimage m

theorem past_fresh (i : P.trace.Index) {E : Set Config} (h : Past P i.1 E) :
    Fresh ((P.trace.block i).cell ∩ E) (P.view (P.decode i.2)).sites := by
  have hj : i.1.val ≤ U.ncard := i.1.isLt.le
  intro ω ν he
  have cell : ω ∈ (P.trace.block i).cell ↔ ν ∈ (P.trace.block i).cell :=
    P.fresh_label hj i.2 ω ν he
  by_cases mem : ω ∈ (P.trace.block i).cell
  · have eq := (P.label_iff hj ω i.2).mp mem
    have hist (k) (hk : k ≤ i.1.val) : P.stage k ω = P.stage k ν := by
      have sub : (P.view (P.stage i.1 ω)).sites ⊆ (P.view (P.stage k ω)).sites :=
        (show Antitone (fun n => (P.view (P.stage n ω)).sites) from antitone_nat_of_succ_le fun n => (P.rule (P.stage n ω)).subset ω) hk
      apply P.untouched
      intro x _ out
      exact he _ (by rw [← eq];exact fun a => out (sub a))
    exact and_congr cell (h ω ν hist)
  exact iff_of_false (fun a => mem a.1) (fun a => mem (cell.mpr a.1))

theorem fresh_le {E G : Set Config} {V : Set Site}
    (sub : E ⊆ G) (me : MeasurableSet E) (mg : MeasurableSet G)
    (fe : Fresh E V) (fg : Fresh G V)
    {f : Config → ℂ} (read : Reads V f) (ok : Integrable f crit) :
    ‖∫ ω in E, f ω ∂crit‖ ≤ ‖∫ ω in G, f ω ∂crit‖ := by
  rw [← integral_indicator me,on_fresh me fe read ok,integral_indicator me,
      ← integral_indicator mg,on_fresh mg fg read ok,integral_indicator mg,
      setIntegral_const,setIntegral_const,norm_smul,norm_smul,Real.norm_of_nonneg
      measureReal_nonneg,Real.norm_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_right (measureReal_mono sub) (norm_nonneg _)

#print axioms past_fresh

end
end KiwiLean.R404.Triangular.Drive

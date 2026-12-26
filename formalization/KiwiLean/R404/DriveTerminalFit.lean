import KiwiLean.R404.DriveTolerance

/-! Approximation of the physical terminal discount by one
deterministic first-passage functional on a continuous path.
The small exceptional event is chosen before the comparison path
and is valid simultaneously for all such paths. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Transform.Radial
local notation "crit" => siteLaw critical

theorem terminal_fit {q K A M C b T h η : ℝ} (qp : 0 < q) (bp : 0 < b)
    (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K) (cp : 0 < C) (hp : 0 < h) (ηp : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r/10 →
      ∃ R : ℝ, ∀ U : Set Site, U.Finite → R ≤ radius U →
      ∀ P : ChartPlan U (radius U ^ (-q)) K A M b,
      Controlled P.toPlan.trace (radius U ^ (-q)) b C →
      ∃ E : Set Config, MeasurableSet E ∧ (crit).real E < η ∧
        ∀ ω ∉ E, ∀ a f : ℝ → ℝ, Reference d T a f →
          (∀ t ∈ Icc 0 T, -(r/10) ≤ a t + f t) → P.closeDriver ω a T (r/10) →
          |alarmDiscount a f T r - P.discount ω| ≤ h + exp (-T) := by
  obtain ⟨r,rp,rs,small⟩ := layer_choice (h:=h) ηp
  refine ⟨r,rp,?_⟩
  intro d dp dr
  obtain ⟨R,ok⟩ := eventually_atTop.mp
    (affordable (K:=K) (A:=A) (C:=C) (T:=T) qp bp rp dp dr small)
  refine ⟨R,?_⟩
  intro U fin big P ctl
  obtain ⟨large,cut,es,thin,free,cheap⟩ := ok _ big
  let G := {ω | r/2 ≤ reflectingCost P.toPlan d ω}
  let H := {ω | h ≤ skipped P.toPlan (3*r) ω}
  have me : MeasurableSet G := measurableSet_le measurable_const
    (finite_local_measurable fin (show Reads U (reflectingCost P.toPlan d) from
      fun ω ν he => congrArg (chargePart K d (radius U ^ (-q)))
        (visits_local P.toPlan.trace _ ω ν he)))
  have ms : MeasurableSet H := measurableSet_le measurable_const
    (finite_local_measurable fin (skipped_local P.toPlan (3*r)))
  refine ⟨G ∪ H,me.union ms,?_,?_⟩
  · exact (measureReal_union_le G H).trans_lt ((add_le_add
      (reflected_tail P.toPlan fin ctl large qp cp kp dp (by positivity : 0 < r/2))
      (skipped_tail P.toPlan fin ctl large qp cp (by positivity) rs hp)).trans_lt cheap)
  intro ω good a f ref low near
  have pos := zero_lt_one.trans_le large
  have paid : P.angleError ω d T (r/10) ≤ r := by
    have fee : reflectingCost P.toPlan d ω < r/2 := lt_of_not_ge (fun m => good (Or.inl m))
    unfold ChartPlan.angleError penalty
    unfold reflectingCost chargePart at fee
    unfold baseError at free
    linarith only [fee,free]
  have fit := P.tracks ω ref dp (by linarith) (by positivity) kp ap ak thin
    (by positivity : 0 ≤ r/10) low near paid
  have e := P.alarm_fit ω fin fit (by linarith) rp.le es cut
  have tail : skipped P.toPlan (3*r) ω < h := lt_of_not_ge (fun m => good (Or.inr m))
  exact e.trans (add_le_add tail.le le_rfl)

#print axioms terminal_fit

end
end KiwiLean.R404.Triangular.Drive

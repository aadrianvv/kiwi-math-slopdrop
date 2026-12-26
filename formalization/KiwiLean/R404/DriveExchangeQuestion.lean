import KiwiLean.R404.DriveExchangeMenu

/-! Each individual reading of an arbitrary finite menu can use its
own colour, anchor and western endpoint. Even when the union of
those readings has no known joint law, each adaptive selection in
one replacement has a proved price. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Exchange
open ProbabilityTheory KiwiLean.R404.GPSRoom
variable {A B : Set Sheets} {a : Sheets}

open KiwiLean.R404.GPSRoom.Signals
variable {m : ℕ} {δ : ℝ} {M : Finset Signal}

open Rhombus Rhombus.ArcRead

structure Question (k : ℕ) where
  count : ℕ
  tests : Fin count → Query
  edge : ∀ i, Mosaic.Contact.Side k (tests i).P
  common : ∃ d x b, ∀ i, tests i ∈ Margin.family k d x b
  accept : Set (Fin count → Bool)

namespace Question
variable {k : ℕ} (T : Question k)

def questions (n : ℕ) (i : Fin T.count) := Mosaic.Contact.test k n (T.tests i)

def reading (n : ℕ) : Set Config :=
  record (odd (k*n)) ⁻¹' (Decision.bits T.questions n ⁻¹' T.accept)

theorem measured (n : ℕ) (i : Fin T.count) : MeasurableSet (T.questions n i) := by
  unfold questions Mosaic.Contact.test
  split
  · exact Mosaic.Contact.hit_measurable ..
  exact (Mosaic.Contact.hit_measurable ..).compl

theorem limit :
    ∃ L, Tendsto (fun n => Exact.mass (T.reading n)) atTop (𝓝 L) := by
  obtain ⟨d,x,b,f⟩ := T.common
  have pos : Decision.Priced (fun n => law (odd (k*n))) T.questions := by
    intro s
    have eq (n) : Decision.positive T.questions n s =
        ⋂ i : s, Mosaic.Contact.test k n (T.tests i.val) := by
      ext G
      simp only [Decision.positive,mem_ofPred_eq,mem_iInter,Subtype.forall,questions]
    simp only [eq]
    exact Mosaic.Contact.limits (F:=fun i : s => T.tests i.val) (d:=d) (x:=x) (b:=b)
      (fun i => f i.val) (fun i => T.edge i.val)
  obtain ⟨L,hL⟩ := pos.classify T.measured T.accept
  refine ⟨L,hL.congr ?_⟩
  intro n
  have q : Measurable (Decision.bits T.questions n) := by
    refine Measurable.of_eval fun i => ?_
    have eq : (fun G => Decision.bits T.questions n G i) =
        (T.questions n i).piecewise (fun _ => true) (fun _ => false) := by
      funext G
      by_cases h : G ∈ T.questions n i <;> simp [Decision.bits,h]
    rw [eq]
    exact Measurable.piecewise (T.measured _ _) measurable_const measurable_const
  rw [law,measureReal_def,Measure.map_apply (record_measurable _)
    (q T.accept.toFinite.measurableSet)]
  rfl

theorem menu (Q : Finset (Question k)) : Priced (Q.image reading) := by
  intro E m
  obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp m
  exact T.limit

#print axioms menu

end Question

end Exchange

end Mosaic

end
end KiwiLean.R404.Triangular.Drive

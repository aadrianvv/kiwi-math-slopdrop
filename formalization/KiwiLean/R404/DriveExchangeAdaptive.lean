import KiwiLean.R404.DriveExchangeStep
import KiwiLean.R404.DriveExchangeQuestion

/-! One may inspect different overlapping and incompatible families
at each address, selected by the full configuration in the other
cells. A decision needs no fixed order of the inspections. -/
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

variable {C : Finset Site} {X : (Site → ℕ) → Set Sheets}

structure Adaptive (M : Finset Signal) (C : Finset Site)
    (X : (Site → ℕ) → Set Sheets) : Prop where
  measured : ∀ l, MeasurableSet (X l)
  localize : ∀ l r, (∀ c ∈ C, l c = r c) → X l = X r
  inspect : ∀ l, ∀ c ∈ C, ∀ a, ∃ E ∈ M, ∀ n : ℕ,
    slice c (X (Function.update l c n)) a = E n

theorem Adaptive.interpolate (h : Adaptive M C X) (n m : ℕ) :
    Chain M n m (X (fun _ => n)) (X (fun _ => m)) C.card 0 := by
  let l := fun (D : Finset Site) (i : Site) => if i ∈ D then m else n
  have grow (D : Finset Site) (sub : D ⊆ C) :
      Chain M n m (X (fun _ => n)) (X (l D)) D.card 0 := by
    induction D using Finset.induction_on with
    | empty =>
      simp only [l,Finset.notMem_empty,ite_false,Finset.card_empty]
      exact Chain.start
    | @insert c D off ih =>
      have step : Step M n m c (X (l D)) (X (l (insert c D))) 0 := by
        refine ⟨h.measured _,h.measured _,∅,0,MeasurableSet.empty,le_rfl,by simp,?_⟩
        intro a _
        obtain ⟨E,i,q⟩ := h.inspect (l D) c (sub (Finset.mem_insert_self ..)) a
        have left : Function.update (l D) c n = l D := by
          funext x
          by_cases e : x = c <;> simp [e,l,off]
        have right : Function.update (l D) c m = l (insert c D) := by
          funext x
          by_cases e : x = c <;> simp [e,l]
        refine ⟨E,i,?_⟩
        rw [← q n,← q m,left,right]
        simp [errors,Exact.mass]
      rw [Finset.card_insert_of_notMem off]
      simpa using (ih (Finset.insert_subset_iff.mp sub).2).next step
  rw [← h.localize (l C) (fun _ => m) (fun i hi => by simp [l,hi])]
  exact grow C (by rfl)

theorem Adaptive.limit (h : Adaptive M C X) (pay : Priced M) :
    ∃ L, Tendsto (fun n => independent.real (X (fun _ => n))) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  let d := ε / (C.card+1:ℝ)
  have p : 0 < d := by unfold d;positivity
  have b : C.card*d < ε := by
    refine (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) p).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨N,ok⟩ := pay.stable p
  refine ⟨N,?_⟩
  intro n hn m hm
  rw [Real.dist_eq]
  exact ((h.interpolate n m).cost (ok _ hn _ hm) p.le).trans_lt (by rwa [zero_add])

theorem contacts {k : ℕ} (Q : Finset (Question k))
    (h : Adaptive (Q.image Question.reading) C X) :
    ∃ L, Tendsto (fun n => independent.real (X (fun _ => n))) atTop (𝓝 L) :=
  h.limit (Question.menu Q)

#print axioms contacts

end Exchange

end Mosaic

end
end KiwiLean.R404.Triangular.Drive

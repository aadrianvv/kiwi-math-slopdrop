import KiwiLean.R404.DriveCellSufficient

/-! Scalar questions for one cell. Only separate limits of the
individual questions in a finite list are needed. An exterior
configuration will select one of them. -/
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

def Priced (M : Finset Signal) := ∀ E ∈ M,
  ∃ L, Tendsto (fun n => Exact.mass (E n)) atTop (𝓝 L)

def Stable (M : Finset Signal) (δ : ℝ) (n m : ℕ) :=
  ∀ E ∈ M, |Exact.mass (E n) - Exact.mass (E m)| ≤ δ

theorem Priced.stable (h : Priced M) (p : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, Stable M δ n m := by
  choose L conv using fun i : M => h i.val i.property
  obtain ⟨N,t⟩ := eventually_atTop.mp (eventually_all.mpr fun i =>
    Metric.tendsto_nhds.mp (conv i) (δ/2) (half_pos p))
  refine ⟨N,?_⟩
  intro n hn m hm E e
  have a := t n hn ⟨E,e⟩
  have b := t m hm ⟨E,e⟩
  rw [Real.dist_eq,abs_lt] at a b
  rw [abs_le]
  constructor <;> linarith

theorem pay {P Q : Set Config} (h : Exact.mass (errors P Q) ≤ δ) :
    |Exact.mass P - Exact.mass Q| ≤ δ := by
  have a : P ⊆ Q ∪ errors P Q := by unfold errors;tauto_set
  have b : Q ⊆ P ∪ errors P Q := by unfold errors;tauto_set
  have u := ((measureReal_mono (μ:=crit) a).trans (measureReal_union_le ..)).trans
    (add_le_add le_rfl h)
  have v := ((measureReal_mono (μ:=crit) b).trans (measureReal_union_le ..)).trans
    (add_le_add le_rfl h)
  unfold Exact.mass
  rw [abs_le]
  constructor <;> linarith

def Read (M : Finset Signal) (n m : ℕ) (δ : ℝ) (P Q : Set Config) :=
  ∃ E ∈ M, Exact.mass (errors P (E n)) ≤ δ ∧ Exact.mass (errors Q (E m)) ≤ δ

theorem Read.price {P Q : Set Config} {e : ℝ}
    (h : Read M n m e P Q) (t : Stable M δ n m) :
    |Exact.mass P - Exact.mass Q| ≤ 2*e + δ := by
  obtain ⟨E,i,l,r⟩ := h
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (pay l),abs_le.mp (pay r),abs_le.mp (t E i)]

#print axioms Read.price

end Exchange

end Mosaic

end
end KiwiLean.R404.Triangular.Drive

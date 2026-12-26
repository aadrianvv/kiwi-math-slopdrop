import KiwiLean.R404.DriveReadSweep

/-! A uniform refill estimate for the actual votes. The endpoint
term uses the unsigned crossing probability even for negative votes. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

def price (T : Query) (n : ℕ) := Exact.mass (Exact.link T.D T.P T.Q T.color n)

theorem vote_motion (T : Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ r : ℕ, r*K ≤ n → ∀ t ≤ r,
      Exact.mass (errors (T.vote n) (shiftConfig (diagonal t) ⁻¹' T.vote n)) ≤
        2*(price T (n+r)-price T n) + 6*ε := by
  obtain ⟨K,ok⟩ := motion T.geometry T.color p
  refine ⟨K,?_⟩
  intro n hn r hr t ht
  have h := ok n hn r hr t ht
  obtain ⟨D,P,Q,b,_⟩ := T
  cases b
  · have eq (A B : Set Config) : errors Aᶜ Bᶜ = errors A B := by unfold errors;tauto_set
    change Exact.mass (errors (Exact.link D P Q false n)ᶜ
      (shiftConfig (diagonal t) ⁻¹' (Exact.link D P Q false n)ᶜ)) ≤ _
    rw [preimage_compl,eq]
    exact h
  exact h

theorem edge (T : Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, ∀ C : ℕ, 0 < C → ∀ᶠ n : ℕ in atTop, ∀ U, Thin U →
      ∀ r : ℕ, r*K ≤ n → n ≤ r*C →
        loss (T.vote n) U ≤ 4*(price T (n+r)-price T n) + ε := by
  have pos : 0 < ε/13 := by positivity
  obtain ⟨K,ok⟩ := vote_motion T pos
  refine ⟨K,?_⟩
  intro C cp
  filter_upwards [cheap T pos cp,eventually_ge_atTop K] with n pay high U thin r hr lo
  obtain ⟨i,hi,cost⟩ := pay U thin r lo
  have m := (vote_search T n).answer
  rw [translate m (diagonal i) U]
  apply (loss_compare m ((measurePreserving_shiftConfig critical _).measurable m) _).trans
  linarith only [cost,ok n high r hr i hi]

#print axioms edge

end Disclosure

end
end KiwiLean.R404.Triangular.Drive

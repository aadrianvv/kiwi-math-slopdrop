import KiwiLean.R404.DriveForceSweep

/-! A common displacement for arbitrarily many fixed rows of gates
and tests. Off one exceptional event, any gate in any row tolerates
any recolouring on that gate's own square. -/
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

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


theorem common_shift [Fintype ι] (J : ι → Query) {ε : ℝ} (p : 0 < ε)
    {C : ℕ} (cp : 0 < C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 320 ≤ t → ∀ n : ℕ, K*t ≤ n →
      ∀ r : ℕ, n ≤ r*C → ∀ F : ι → Finset Site, (∀ a, Aligned (F a) t) →
        ∃ j ≤ r, Exact.mass (⋃ a, fragile (J a) n t (displaced (F a) (diagonal j))) ≤ ε := by
  let δ := ε / (Fintype.card ι+1:ℝ)
  have dp : 0 < δ := by unfold δ;positivity
  have sm : Fintype.card ι * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  choose K _ applyK using fun a => sweep (J a) dp cp
  refine ⟨(∑ a, K a)+1,Nat.succ_pos _,?_⟩
  intro t ht n big r hi F rows
  let l := r/(3*t)+1
  have step : r ≤ l*(3*t) := by
    unfold l
    rw [add_one_mul,mul_comm (r/(3*t))]
    have := Nat.mod_add_div r (3*t)
    have := Nat.mod_lt r (show 0 < 3*t by omega)
    omega
  have b : n ≤ l*(3*C)*t := hi.trans ((Nat.mul_le_mul_right C step).trans_eq (by ring))
  let G := fun a i => fragile (J a) n t (displaced (F a) (shift t i))
  have ok (a) : ∑ i ∈ Finset.range l, Exact.mass (G a i) ≤ l*δ := by
    have low : K a ≤ ∑ j, K j :=
      Finset.single_le_sum (f:=K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact applyK a t ht n ((Nat.mul_le_mul_right _ (low.trans (Nat.le_succ _))).trans big)
      l b (F a) (rows a)
  have total : ∑ i ∈ Finset.range l, Exact.mass (⋃ a, G a i) ≤ l*ε := by
    refine (Finset.sum_le_sum (fun i _ =>
      measureReal_iUnion_fintype_le (μ:=crit) (fun a => G a i))).trans ?_
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun a _ => ok a)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg _)
  by_contra! no
  have each (i) (m : i ∈ Finset.range l) : ε < Exact.mass (⋃ a, G a i) := by
    have low : i ≤ r/(3*t) := Nat.le_of_lt_succ (Finset.mem_range.mp m)
    exact no _ ((Nat.mul_le_mul_right _ low).trans (Nat.div_mul_le_self r _))
  have small := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) each
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at small
  exact small.not_ge total

#print axioms common_shift

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive

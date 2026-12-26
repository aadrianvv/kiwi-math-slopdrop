import KiwiLean.R404.DriveBlockMoment
import KiwiLean.R404.DriveBlockShield

/-! A bound for the sum of refill costs on any family of disjoint
interior blocks using a search from either terminal. -/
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


theorem projected {T : Query} (h : Search (T.vote n) W) (ht : 20 ≤ t)
    (room : ∀ z ∈ F, Room T n z t)
    {p : ℝ} (low : ∀ z ∈ F, p ≤ Exact.mass (white z t)) :
    p * (∑ z ∈ F, loss (T.vote n) (boxAround z (t/4))) ≤
      ∫ ω, score W t F ω * yes (T.vote n) ω ∂crit := by
  rw [score_sum h (bounded_yes h.answer),Finset.mul_sum]
  refine Finset.sum_le_sum fun z m => ?_
  rw [answer h,mul_comm]
  exact (mul_le_mul_of_nonneg_left (low z m) measureReal_nonneg).trans
    (vote_harris (room z m) ht)

theorem estimate {T : Query} (h : Search (T.vote n) W) (ht : 20 ≤ t)
    (room : ∀ z ∈ F, Room T n z t)
    {p : ℝ} (low : ∀ z ∈ F, p ≤ Exact.mass (white z t))
    (sep : Separated F t)
    {δ : ℝ} (small : ∀ z ∈ F, (crit).real (queried W (boxAround z t)) ≤ δ)
    {m : ℝ} (pos : 0 < m) (card : (F.card : ℝ)*δ ≤ m^2) :
    p * (∑ z ∈ F, loss (T.vote n) (boxAround z (t/4))) ≤ m := by
  refine (projected h ht room low).trans ?_
  let f := score W t F
  let g := yes (T.vote n)
  have a : Integrable (fun ω => f ω * g ω) crit := score_integrable h (bounded_yes h.answer)
  have b : Integrable (fun ω => f ω ^2) crit := square_integrable h
  have cmp : (∫ ω, 2*m * (f ω * g ω) ∂crit) ≤ ∫ ω, f ω ^2 + m^2 ∂crit := by
    apply integral_mono (a.const_mul _) (b.add (integrable_const _))
    intro ω
    have y : |g ω| ≤ 1 := (bounded_yes h.answer).small ω
    have s : g ω ^2 ≤ 1 := by nlinarith [sq_abs (g ω),abs_nonneg (g ω)]
    change 2*m*(f ω*g ω) ≤ f ω ^2 + m^2
    nlinarith [sq_nonneg (f ω-m*g ω),mul_le_mul_of_nonneg_left s (sq_nonneg m)]
  rw [integral_const_mul,integral_add b (integrable_const _),integral_const,probReal_univ,one_smul] at cmp
  have lim : (∫ ω, f ω ^2 ∂crit) ≤ m^2 := by
    refine (moment h sep).trans ((Finset.sum_le_sum small).trans ?_)
    simpa only [Finset.sum_const,nsmul_eq_mul] using card
  change (∫ ω, f ω * g ω ∂crit) ≤ m
  apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
  linarith only [cmp,lim]

#print axioms estimate

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive

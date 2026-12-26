import KiwiLean.R404.DriveReadBound
import KiwiLean.R404.DriveReadArm

/-! The sum of squared pivotal probabilities vanishes uniformly
over every signed segment query and every finite selection of sites.
In particular the total influence on any O(n²) sites is o(n). -/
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

theorem squared_decay {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Query) (F : Finset Site),
      ∑ x ∈ F, influence (T.vote n) x ^2 ≤ ε := by
  have pos : 0 < ε/8 := by positivity
  filter_upwards [small_search pos] with n small T F
  let P := fun x => (crit).real (sitesRead T n x) ≤ ε/8
  have h := (vote_search T n).squares (vote_monotone T n) (F.filter P) pos.le
    (fun _ m => (Finset.mem_filter.mp m).2)
  have g := (reverse_search T n).squares (vote_monotone T n) (F.filter fun x => ¬ P x) pos.le
    (fun x m => (small T x).resolve_left (Finset.mem_filter.mp m).2)
  rw [← Finset.sum_filter_add_sum_filter_not F P]
  exact (add_le_add h g).trans_eq (by ring)

theorem weighted_decay {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Query) (F : Finset Site) (a : Site → ℝ),
      (∑ x ∈ F, a x * influence (T.vote n) x) ^2 ≤ (∑ x ∈ F, a x ^2) * ε := by
  filter_upwards [squared_decay p] with n small T F a
  exact (Finset.sum_mul_sq_le_sq_mul_sq F a (influence (T.vote n))).trans
    (mul_le_mul_of_nonneg_left (small T F) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem total_decay {ε C : ℝ} (p : 0 < ε) (c : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Query) (F : Finset Site), (F.card : ℝ) ≤ C*n^2 →
      ∑ x ∈ F, influence (T.vote n) x ≤ ε*n := by
  have pos : 0 < ε^2/C := by positivity
  filter_upwards [weighted_decay pos] with n small T F card
  have h := small T F (fun _ => 1)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have le := h.trans (mul_le_mul_of_nonneg_right card pos.le)
  rw [show C*n^2 * (ε^2/C) = (ε*n)^2 by field_simp] at le
  exact le_of_sq_le_sq le (by positivity)

#print axioms squared_decay
#print axioms total_decay

end Disclosure

end
end KiwiLean.R404.Triangular.Drive

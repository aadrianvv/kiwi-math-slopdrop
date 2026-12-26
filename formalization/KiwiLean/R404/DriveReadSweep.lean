import KiwiLean.R404.DriveReadMotion
import KiwiLean.R404.DriveReadArea
import KiwiLean.R404.DriveReadShift

/-! Simultaneous control of all translated refills. A set of sites
containing at most one point of each lattice diagonal has disjoint
translates in the diagonal direction. -/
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

def Thin (U : Set Site) := Set.InjOn (fun x : Site => x.1-x.2) U

theorem Thin.off (thin : Thin U) {i j : ℕ} (e : i ≠ j) :
    Disjoint (drag (diagonal i) U) (drag (diagonal j) U) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,m,rfl⟩ ⟨y,q,eq⟩
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  simp only [diagonal,Prod.fst_add,Prod.snd_add] at a b
  have same := thin m q (by change x.1-x.2 = y.1-y.2;omega)
  subst y
  omega

theorem sweep (T : Query) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ U, Thin U → ∀ r : ℕ,
      ∑ i ∈ Finset.range r, loss (T.vote n) (drag (diagonal i) U) ≤ ε*n := by
  filter_upwards [all_sites T.D p] with n pay U thin r
  let L := fun i => trim T.D n (drag (diagonal i) U)
  have dis : (Finset.range r : Set ℕ).PairwiseDisjoint L := by
    intro i _ j _ e
    exact Finset.disjoint_left.mpr fun _ m q =>
      Set.disjoint_left.mp (thin.off e) (trimmed.mp m).2 (trimmed.mp q).2
  have sub : ((Finset.range r).biUnion L : Set Site) ⊆ (stretch T.D n).sites := by
    intro x h
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp h
    exact (trimmed.mp m).1
  apply (Finset.sum_le_sum (fun i _ => cut T n (drag (diagonal i) U))).trans
  have h := pay T _ sub
  rw [Finset.sum_biUnion dis] at h
  exact h

theorem cheap (T : Query) {ε : ℝ} (p : 0 < ε) {C : ℕ} (c : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ U, Thin U → ∀ r : ℕ, n ≤ r*C →
      ∃ i ≤ r, loss (T.vote n) (drag (diagonal i) U) ≤ ε := by
  have cp : 0 < (C:ℝ) := by exact_mod_cast c
  filter_upwards [sweep T (div_pos p cp),eventually_gt_atTop (0:ℕ)] with n pay np U thin r nr
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro eq;subst r;simp at nr;omega)
  have high : (ε/C)*n ≤ (r:ℝ)*ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ cp]
    have a : (n:ℝ) ≤ r*C := by exact_mod_cast nr
    exact (mul_le_mul_of_nonneg_left a p.le).trans_eq (by ring)
  by_contra! no
  have h := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr rp.ne')
    (fun i m => no i (Finset.mem_range.mp m).le)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact h.not_ge ((pay U thin r).trans high)

#print axioms cheap

end Disclosure

end
end KiwiLean.R404.Triangular.Drive

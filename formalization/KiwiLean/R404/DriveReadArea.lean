import KiwiLean.R404.DriveReadDecay
import KiwiLean.R404.DriveReadLoss

/-! A uniform box for the support of a fixed vote. Intersecting
the replacement set with this finite support does not change the
resampling error at all. -/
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

def width (D : Rect) := D.xlo.natAbs + D.xhi.natAbs + D.ylo.natAbs + D.yhi.natAbs

theorem cover : (stretch D n).sites ⊆ boxAround 0 (width D * n) := by
  intro u m
  have cmp (i : ℤ) (p : i.natAbs ≤ width D) :
      -((width D * n : ℕ) : ℤ) ≤ i*n ∧ i*n ≤ ((width D * n : ℕ) : ℤ) := by
    rw [Nat.cast_mul,← neg_mul]
    exact ⟨mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n),
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n)⟩
  rw [boxAround_eq_prod]
  simp only [mem_prod,mem_Icc,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub]
  exact ⟨⟨(cmp D.xlo (by unfold width;omega)).1.trans m.1,
    m.2.1.trans (cmp D.xhi (by unfold width;omega)).2⟩,
    (cmp D.ylo (by unfold width;omega)).1.trans m.2.2.1,
    m.2.2.2.trans (cmp D.yhi (by unfold width;omega)).2⟩

theorem all_sites (D : Rect) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Query, ∀ F : Finset Site, (F : Set Site) ⊆ (stretch D n).sites →
      ∑ x ∈ F, influence (T.vote n) x ≤ ε*n := by
  filter_upwards [total_decay p (C:=((2*width D+1:ℕ):ℝ)^2) (by positivity),
    eventually_gt_atTop (0:ℕ)] with n pay np T F sub
  apply pay
  have h := Set.ncard_le_ncard (sub.trans cover) (finite_boxAround ..)
  rw [Set.ncard_coe_finset,ncard_boxAround] at h
  have eq : F.card ≤ (2*width D+1)^2 * n^2 := by
    rw [← mul_pow,add_mul,one_mul,mul_assoc]
    exact h.trans (Nat.pow_le_pow_left (by omega) _)
  exact_mod_cast eq

def trim (D : Rect) (n : ℕ) (U : Set Site) := ((finite_boxAround ..).subset (cover (D:=D) (n:=n))).toFinset.filter (· ∈ U)

theorem trimmed : x ∈ trim D n U ↔ x ∈ (stretch D n).sites ∧ x ∈ U := by simp [trim]

theorem cut (T : Query) (n : ℕ) (U : Set Site) :
    loss (T.vote n) U ≤ ∑ x ∈ trim T.D n U, influence (T.vote n) x := by
  have eq : alt U (T.vote n) = alt (trim T.D n U) (T.vote n) := by
    ext p
    simp only [alt,mem_preimage]
    apply Query.vote_local
    intro x m
    by_cases q : x ∈ U
    · rw [refresh_in q,refresh_in (show x ∈ (trim T.D n U : Set Site) from trimmed.mpr ⟨m,q⟩)]
    rw [refresh_out q,refresh_out (show x ∉ (trim T.D n U : Set Site) from
      fun t => q (trimmed.mp t).2)]
  unfold loss
  rw [eq]
  exact loss_bound (vote_search T n).answer _

#print axioms all_sites
#print axioms cut

end Disclosure

end
end KiwiLean.R404.Triangular.Drive

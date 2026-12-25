import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularClockThreads
import KiwiLean.R404.TriangularShortcutClosedArms
/-! Disk-reaching, ordered alternating paths yield bounded four-path witnesses
on the genuine board simply by taking first contact with a smaller axial rim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set KiwiLean.R398 KiwiLean.R398.Arm
theorem true_threads_crop {w:Config} {R:ℝ} {t:ℕ} (tp:1≤t) (near:2*(t:ℝ)<R)
    {T:Set Site} (far:∀x∈T,R≤euclideanRadius x) (h:w∈alternating T) :
    ∃A:Threads w {z|latticeDist 0 z=t},∀i,A.region i⊆boxAround 0 t := by
  obtain ⟨A⟩:=h
  refine ⟨⟨A.direction,A.ordered,A.first,fun n=>A.region n ∩ boxAround 0 t,
    fun j l ne => (A.disjoint ne).mono inter_subset_left inter_subset_left,
    fun n _ h=>A.colored n _ h.1,?_⟩,fun _=>inter_subset_right⟩
  intro n
  obtain ⟨x,xe,W⟩:=A.reaches n
  refine walk_first_hit_radius_prefix W
    ((adjacent_latticeDist_le_one (neighbor_adjacent _)).trans tp) ?_
  intro hit
  have b:siteRadius x≤t:=by simpa [boxAround,latticeDist] using hit
  exact near.not_ge ((far x xe).trans ((euclideanRadius_le_two_siteRadius _).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (by norm_num))))
#print axioms true_threads_crop
end KiwiLean.R404.Triangular.Clock

import KiwiLean.R404.Dec25CorridorClippedPaint
import KiwiLean.R404.TileCharts
import KiwiLean.R404.QuadAxis

/-! The finite rhombus is hole-free at every mesh, and
its normalized conformal charts exist without a hypothesis. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
open GPSPlane.Cutoff.Moment.Corridor

theorem member {x : Site} {n : ℕ} : x ∈ sites n ↔ |x.1| ≤ n ∧ |x.2| ≤ n := by
  simp only [sites,Set.mem_ofPred_eq,Bool.forall_bool,axis,Bool.false_eq_true,ite_true,ite_false]
  exact and_comm

theorem domain (n : ℕ) : Domain (sites n) := by
  have zero : 0 ∈ sites n := by simp [member]
  refine ⟨?_,zero,?_,?_⟩
  · have f := finite_Icc (-(n:ℤ)) (n:ℤ)
    exact (f.prod f).subset fun _ h =>
      ⟨abs_le.mp (member.mp h).1,abs_le.mp (member.mp h).2⟩
  · intro x hx
    apply walk_in_coordinate_interval
    intro z h
    rw [member] at hx ⊢
    simp only [coordBetween,Prod.fst_zero,Prod.snd_zero] at h
    simp only [abs_le] at hx ⊢
    omega
  intro x out R
  obtain ⟨k,large⟩ := exists_nat_gt (2*R)
  have far (y : Site) (b : Bool) (e : axis b y = (k:ℤ)) : R < euclideanRadius y := by
    have le := coord_bound b (center y)
    rw [center_coord,e,Int.cast_natCast,abs_of_nonneg (by positivity),center_norm] at le
    linarith
  rw [member] at out
  by_cases a : |x.1| ≤ n
  · refine ⟨((k:ℤ),x.2),walk_in_coordinate_interval _ _ _ ?_,far _ true rfl⟩
    intro z h
    simp only [coordBetween] at h
    simp only [mem_compl_iff,member,abs_le]
    simp only [abs_le] at a out
    omega
  refine ⟨(x.1,(k:ℤ)),walk_in_coordinate_interval _ _ _ ?_,far _ false rfl⟩
  intro z h
  simp only [coordBetween] at h
  simp only [mem_compl_iff,member,abs_le]
  simp only [abs_le] at a out
  omega

def charts (n : ℕ) : DiskMap (sites n) :=
  Classical.choice (TileDomain.Mapping.domain_charts _ (domain n))

#print axioms charts
end Square

end
end KiwiLean.R404.Triangular.QuadLimit

import KiwiLean.R404.MomentSplice
import KiwiLean.R404.MomentConditionalLimit

/-! # The finite exceptional set for annular replacement -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open KiwiLean.R398 KiwiLean.R398.Arm Real GPSLocal.Splice
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def unsafeBand (r b : ℕ) := obstruction r b ∪ flipColors ⁻¹' obstruction r b

theorem unsafe_local {r b : ℕ} (rb : r ≤ b) :
    Pivotal.ReadsSites (boxAround 0 b) (unsafeBand r b) := by
  have read : Pivotal.ReadsSites (boxAround 0 b) (obstruction r b) := by
    intro w v eq
    exact and_congr (wildcard_local (fun {x} hx => eq x (Nat.le_trans hx.1 rb)) (fun {_} _ => rfl))
      (ArmMenger.shell_reads _ _ _ _ w v (fun _ hx => eq _ hx.1))
  intro w v eq
  exact or_congr (read w v eq)
    (read (flipColors w) (flipColors v) (fun x hx => congrArg Bool.not (eq x hx)))

theorem unsafe_meas {r b : ℕ} (rb : r ≤ b) : MeasurableSet (unsafeBand r b) := by
  have m : ReadsColors (boxAround 0 b) (unsafeBand r b) :=
    fun {_ _} h => unsafe_local rb _ _ (fun _ hx => h hx)
  exact m.measurableSet (finite_boxAround ..)

theorem unsafe_price {K L : ℝ} (k1 : 1 ≤ K) (l1 : 1 ≤ L)
    (fr : FrozenOrder K) (fv : FiveOrder L) {r b : ℕ} (rp : 1 ≤ r) (rb : r < b) :
    (siteLaw half).real (unsafeBand r b) ≤ 8*K*L*(r:ℝ)^(3/4:ℝ)/(b:ℝ)^2 := by
  have m : MeasurableSet (obstruction r b) := by
    have read : ReadsColors (boxAround 0 b) (obstruction r b) := by
      intro w v eq
      exact and_congr (wildcard_local (fun {_} hx => eq (Nat.le_trans hx.1 rb.le)) (fun {_} _ => rfl))
        (ArmMenger.shell_reads _ _ _ _ w v (fun _ hx => eq hx.1))
    exact read.measurableSet (finite_boxAround ..)
  apply (measureReal_union_le ..).trans
  change _ + (siteLaw KiwiLean.R398.Arm.critical).real (flipColors ⁻¹' obstruction r b) ≤ _
  rw [← map_measureReal_apply measurable_flipColors m,criticalLaw_map_flip]
  have bd := obstruction_price k1 l1 fr fv rp rb
  exact (add_le_add bd bd).trans_eq (by ring)

theorem unsafe_safe {r b : ℕ} {u : Config} (root : physicalArms 0 r u)
    (ok : u ∉ unsafeBand r b) : safe u r b := by
  have mirror : physicalArms 0 r (flipColors u) := by
    obtain ⟨A,loc⟩ := (at_origin ..).mp root
    exact (at_origin ..).mpr ⟨Splice.reverse A,loc⟩
  exact ⟨fun h => ok (.inl ⟨(frozen_center ..).mpr root,h⟩),
    fun h => ok (.inr ⟨(frozen_center ..).mpr mirror,h⟩)⟩

theorem disk_root {R : ℝ} {s : ℕ} (sp : 1 ≤ s) (near : 2*(s:ℝ) < R)
    {w : Config} (arm : w ∈ Clock.alternating (Clock.diskExit R)) : physicalArms 0 s w := by
  obtain ⟨A⟩ := arm
  apply (at_origin ..).mpr
  refine ⟨⟨A.direction,A.ordered,A.first,fun n => A.region n ∩ boxAround 0 s,
    fun j l ne => (A.disjoint ne).mono inter_subset_left inter_subset_left,
    fun n _ h => A.colored n _ h.1,?_⟩,fun _ => inter_subset_right⟩
  intro n
  obtain ⟨z,far,W⟩ := A.reaches n
  refine walk_first_hit_radius_prefix W
    ((adjacent_latticeDist_le_one (Clock.neighbor_adjacent _)).trans sp) ?_
  intro hit
  have bd : siteRadius z ≤ s := by simpa [boxAround,latticeDist] using hit
  exact near.not_ge ((show R ≤ euclideanRadius z from far).trans
    ((euclideanRadius_le_two_siteRadius _).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr bd) (by norm_num))))

theorem root_extension {R : ℝ} {r b s t : ℕ} (rp : 1 ≤ r) (rb : r+1 < b)
    (bs : b+1 < s) (st : s < t) (near : 2*(s:ℝ) < R) (j : Site) (w : Config)
    (gate : w ∈ exitAt R j)
    (left : shiftConfig j w ∉ unsafeBand r b) (right : shiftConfig j w ∉ unsafeBand b s) :
    physicalArms j t w ↔ w ∈ frozen j r t := by
  have inner : physicalArms 0 s (shiftConfig j w) := disk_root (by omega) near gate
  have a := unsafe_safe (physical_mono rp (by omega) inner) left
  have c := unsafe_safe (physical_mono (by omega) (by omega) inner) right
  have eq := frozen_extension rb bs st a c inner
  have shift : w ∈ frozen j r t ↔ shiftConfig j w ∈ frozen 0 r t := by
    have e := wildcard_shift j 0 r t w (fun _ => false)
    rw [add_zero] at e
    exact e
  rw [shift,← eq]
  simpa only [add_zero] using physical_shift j 0 t w

#print axioms unsafe_price
#print axioms root_extension
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

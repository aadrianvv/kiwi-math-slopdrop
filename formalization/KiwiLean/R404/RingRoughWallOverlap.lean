import KiwiLean.R404.RingRoughWallAngular
import KiwiLean.R404.Dec25CorridorCommonTerminals

/-! Any pair of terminals sharing an unbounded number of sites inside
the path domain becomes deterministic. This deletion is valid even
inside mixed intersections whose other events use all the common sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {S : Set Signal} {E : Signal}

def Vanishes (E : Signal) :=
  Tendsto (fun n => (siteLaw critical).real (E n)) atTop (𝓝 0)

theorem Vanishes.adjoin (h : Vanishes E) (ms : ∀ n, MeasurableSet (E n)) : Adjoin S E := by
  refine ⟨ms,fun W _ F _ => ⟨0,?_⟩⟩
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun _ => measureReal_mono (fun _ hx => hx.1.2) (measure_ne_top _ _)) h

theorem Probe.adjoin_vote (H : Probe) (p q : Tile) (ok : Adjoin S (H.part p q)) :
    Adjoin S (H.vote p q) := by
  unfold Probe.vote
  split
  · exact ok
  exact ok.neg

def Overlap (H : Probe) (p q : Tile) : Prop :=
  ∃ F : ℕ → Finset Site, (∀ n, ∀ x ∈ F n,
    x ∈ sites H.D n ∧ x ∈ (p n).sites ∧ x ∈ (q n).sites) ∧ Tendsto (fun n => (F n).card) atTop atTop

theorem Probe.core_measurable (H : Probe) (p q : Tile) (n : ℕ) :
    MeasurableSet {ω : Config | across (sites H.D n ∩ {x | ω x = H.b})
      (p n).sites (q n).sites} := by
  apply path_measurable
  intro x
  by_cases h : x ∈ sites H.D n
  · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and]
    exact (measurableSet_singleton H.b).preimage (measurable_pi_apply _)
  simp [h]

theorem Overlap.absent {H : Probe} {p q : Tile} (many : Overlap H p q) :
    Vanishes (fun n => (H.part p q n)ᶜ) := by
  obtain ⟨F,sub,big⟩ := many
  refine (overlap_eventually_true (p:=critical) rfl (sites H.D)
    (fun n => (p n).sites) (fun n => (q n).sites) H.b F sub big).congr ?_
  intro n
  exact ((measurePreserving_shiftConfig critical (H.z n)).measureReal_preimage
    (H.core_measurable p q n).compl.nullMeasurableSet).symm

theorem Overlap.adjoin {H : Probe} {p q : Tile} (many : Overlap H p q) :
    Adjoin S (H.vote p q) := by
  apply H.adjoin_vote
  simpa only [compl_compl] using
    (many.absent.adjoin (S:=S) (fun n => (H.measurable p q n).compl)).neg

#print axioms Overlap.adjoin
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

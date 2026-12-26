import KiwiLean.R404.RingRoughBankSector
import KiwiLean.R404.RingRoughBankPrice

/-! Every primitive bit is increasing in the original site field. It
either requires an open path or prohibits a closed path, with one
literal rectangle at each end. Finite disjunction and complementation
reconstruct a path with arbitrary finite unions at both ends. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
structure Probe where
  z : ℕ → Site
  D : Banks
  b : Bool
  P : Banks
  Q : Banks

variable (H : Probe)

def Probe.test (A B : ℕ → Set Site) : Signal := fun n =>
  shiftConfig (H.z n) ⁻¹' {ω | across {x | x ∈ sites H.D n ∧ ω x = H.b} (A n) (B n)}

def Probe.part (p q : Tile) := H.test (fun n => (p n).sites) (fun n => (q n).sites)

def Probe.vote (p q : Tile) : Signal :=
  if H.b then H.part p q else fun n => (H.part p q n)ᶜ

def Probe.votes := {E | ∃ p ∈ H.P, ∃ q ∈ H.Q, H.vote p q = E}

theorem Probe.increasing (p q : Tile) (n : ℕ) :
    Monotone (fun ω => ω ∈ H.vote p q n) := by
  intro ω v le
  unfold vote
  split
  next b =>
    rintro ⟨x,hx,y,hy,w⟩
    refine ⟨x,hx,y,hy,w.mono ?_⟩
    rintro t ⟨ht,col⟩
    refine ⟨ht,le_antisymm (by rw [b]; exact Bool.le_true _) ?_⟩
    exact col.symm.le.trans (le (H.z n+t))
  next b =>
    have off : H.b = false := Bool.eq_false_iff.mpr b
    rintro no ⟨x,hx,y,hy,w⟩
    apply no
    refine ⟨x,hx,y,hy,w.mono ?_⟩
    rintro t ⟨ht,col⟩
    exact ⟨ht,le_antisymm ((le (H.z n+t)).trans col.le) (by rw [off];exact Bool.false_le _)⟩

theorem Probe.measurable (p q : Tile) (n : ℕ) : MeasurableSet (H.part p q n) := by
  refine MeasurableSet.preimage ?_ (measurePreserving_shiftConfig critical _).measurable
  apply path_measurable
  intro x
  by_cases h : x ∈ sites H.D n
  · simp only [mem_ofPred_eq,h,true_and]
    exact (measurableSet_singleton H.b).preimage (measurable_pi_apply _)
  simp [h]

def Probe.read := H.test (sites H.P) (sites H.Q)

theorem Probe.split : H.read = anyPath ((H.P ×ˢ H.Q).image fun t => H.part t.1 t.2) := by
  ext n ω
  simp only [anyPath,Finset.mem_image,Finset.mem_product,mem_ofPred_eq]
  constructor
  · rintro ⟨x,⟨p,hp,xp⟩,y,⟨q,hq,yq⟩,w⟩
    exact ⟨_,⟨(p,q),⟨hp,hq⟩,rfl⟩,x,xp,y,yq,w⟩
  rintro ⟨_,⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩,x,xp,y,yq,w⟩
  exact ⟨x,⟨p,hp,xp⟩,y,⟨q,hq,yq⟩,w⟩

theorem Probe.adjoin {S : Set Signal} (sub : H.votes ⊆ S) : Adjoin S H.read := by
  rw [H.split]
  apply split_paths
  simp only [Finset.mem_image,Finset.mem_product]
  rintro _ ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
  have h : H.vote p q ∈ S := sub ⟨p,hp,q,hq,rfl⟩
  unfold vote at h
  split at h
  · exact basic h (H.measurable p q)
  simpa only [compl_compl] using (basic h (fun n => (H.measurable p q n).compl)).neg

#print axioms Probe.increasing
#print axioms Probe.adjoin
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

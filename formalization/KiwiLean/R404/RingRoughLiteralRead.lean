import KiwiLean.R404.RingRoughLiteralPrice

/-! Every surviving price in the angular problem comes from one
actual rectangle with two contained terminals. The reduction treats
both colors and allows clips onto a single long side. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room
variable (R : Room) {t : Quadrant → Bool}

theorem empty_vote (none : ∀ v, t v ≠ true) :
    Adjoin {E | Literal E} (R.vote t) := by
  have eq : R.cross t = fun _ => (univ : Set Config)ᶜ := by
    funext n
    rw [compl_univ]
    apply eq_empty_iff_forall_notMem.mpr
    rintro u ⟨x,_,_,_,walk⟩
    exact none _ walk.1.1.2
  unfold vote
  rw [eq]
  split
  · exact full.neg
  exact full.neg.neg

theorem clip_cross {d : Tile} (eq : piece R.w R.c t =ᶠ[atTop] fun n => (d n).sites) :
    (testBox d R.b).part (joint R.p d) (joint R.q d) =ᶠ[atTop] R.cross t := by
  filter_upwards [eq] with n he
  ext u
  simp only [Probe.part,Probe.test,testBox,zero_shift,preimage_id,sites_single,joint_sites,
    cross,crossPiece,he,sameColour_sites]
  exact ⟨fun ⟨x,hx,y,hy,w⟩ => ⟨x,hx.1,y,hy.1,w⟩,
    fun ⟨x,hx,y,hy,w⟩ => ⟨x,⟨hx,w.1.1⟩,y,⟨hy,w.target_mem.1⟩,w⟩⟩

theorem literal_adjoin (pat : cartesianPattern t) :
    Adjoin {E | Literal E} (R.vote t) := by
  by_cases hit : ∃ v, t v = true
  case neg => exact R.empty_vote (not_exists.mp hit)
  obtain ⟨v,hv⟩ := hit
  obtain ⟨a,b,eq⟩ := pat
  rw [eq,Bool.and_eq_true] at hv
  let d := R.literal a b
  have wide := R.literal_wide a b ⟨_,hv.1⟩ ⟨_,hv.2⟩
  have rate := R.literal_rated a b
  have sub (n) : (joint R.p d n).sites ⊆ (d n).sites ∧ (joint R.q d n).sites ⊆ (d n).sites := by
    rw [joint_sites,joint_sites]
    exact ⟨inter_subset_right,inter_subset_right⟩
  have far : Remote (joint R.p d) (joint R.q d) := by
    obtain ⟨r,rp,gap⟩ := R.gap
    refine ⟨r,rp,?_⟩
    filter_upwards [gap] with n good x hx y hy
    rw [joint_sites] at hx hy
    exact good x hx.1 y hy.1
  have test := add_literal R.b rate wide (R.src.rated.joint rate) (R.dst.rated.joint rate)
    (R.clip_stable a b wide R.source_port) (R.clip_stable a b wide R.target_port) sub far
  apply test.congr _ (R.measurable t)
  filter_upwards [R.clip_cross (R.literal_exact a b eq)] with n he
  unfold Probe.vote vote
  rw [show (testBox d R.b).b = R.b by rfl]
  split
  · exact he
  exact congrArg (fun s : Set Config => sᶜ) he

#print axioms literal_adjoin
end Banks.Room
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

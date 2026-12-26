import KiwiLean.R404.RingRoughRelocatePath

/-! Once all literal boxes are read on a coupling, every masked
rectangular child on that same coupling is readable. Empty and
negligible terminal clips use no extra input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {G : ℕ → ℝ → Config} {E : Signal}

def Correct (G : ℕ → ℝ → Config) :=
  ∀ n, MeasurePreserving (G n) uniform (siteLaw critical)

def Complete (G : ℕ → ℝ → Config) :=
  Correct G ∧ ∀ E, Literal E → Reads G E

theorem Vanishes.read (h : Vanishes E) (law : Correct G)
    (ms : ∀ n, MeasurableSet (E n)) : Reads G E := by
  apply eventCauchy_of_read_limit uniform _ ∅
  refine h.congr fun n => ?_
  simp only [errors,sdiff_empty,empty_sdiff,union_empty]
  exact ((law n).measureReal_preimage (ms n).nullMeasurableSet).symm

theorem Complete.clipped (ok : Complete G) {p q d : Tile} (b : Bool)
    (a : Rated d) (wide : Wide d) (x : Rated p) (y : Rated q)
    (lx : Locked fun n => (p n).sites.Nonempty) (ly : Locked fun n => (q n).sites.Nonempty)
    (sub : ∀ n, (p n).sites ⊆ (d n).sites ∧ (q n).sites ⊆ (d n).sites) (far : Remote p q) :
    Reads G ((testBox d b).vote p q) := by
  by_cases h : Tiny (testBox d b) p q ∨ Tiny (testBox d b) q p
  · have v : Vanishes ((testBox d b).part p q) := by
      rcases h with t|t
      · exact t.vanishes
      rw [Probe.reverse]
      exact t.vanishes
    have read := v.read ok.1 ((testBox d b).measurable p q)
    unfold Probe.vote
    split
    · exact read
    exact read.neg
  obtain ⟨u,v⟩ := not_or.mp h
  have lp := live_of_lock lx u
  have lq := live_of_lock ly v
  exact ok.2 _ ⟨d,p,q,b,a,wide,x,lp,x.long lp far u,y,lq,y.long lq far.symm v,sub,far,rfl⟩

theorem Complete.rectangle (ok : Complete G) (bit : RectBit E) : Reads G E := by
  obtain ⟨R,t,⟨a,b,eq⟩,rfl⟩ := bit
  by_cases hit : ∃ v, t v = true
  case neg =>
    have no : R.cross t = fun _ => ∅ := by
      funext n
      apply eq_empty_iff_forall_notMem.mpr
      rintro u ⟨x,_,_,_,walk⟩
      exact hit ⟨_,walk.1.1.2⟩
    have read : Reads G (R.cross t) := by rw [no]; exact eventCauchy_empty uniform
    unfold Room.vote
    split
    · exact read
    exact read.neg
  obtain ⟨v,hv⟩ := hit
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
  apply (ok.clipped R.b rate wide (R.src.rated.joint rate) (R.dst.rated.joint rate)
    (R.clip_stable a b wide R.source_port) (R.clip_stable a b wide R.target_port) sub far).congr
  filter_upwards [R.clip_cross (R.literal_exact a b eq)] with n he
  unfold Probe.vote Room.vote
  rw [show (testBox d R.b).b = R.b by rfl]
  split
  · exact he
  exact congrArg (fun s : Set Config => sᶜ) he

#print axioms Complete.rectangle
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

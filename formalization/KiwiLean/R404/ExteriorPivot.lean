import KiwiLean.R404.ExteriorRoute

/-! Glue the stopped outside walks to the four central spokes using
the last circuit on each route. For either forced colour at the
origin this yields the corresponding board crossing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Function RectPivotal
open scoped Classical

variable {n R m h N : ℕ} {z : Site} {u : Bool → Bool → Site} {ω : Config}

private def forcedSites (n : ℕ) (z : Site) (ω : Config) (s : Bool) : Set Site :=
  {x | update ω z (!s) x = !s} ∩ axisRectangle 0 0 n n

theorem paint_colour {s : Bool} {x : Site} :
    x ∈ openSites (paint s ω) ↔ ω x = !s := by
  change paint s ω x = true ↔ _
  cases s <;> simp [paint,KiwiLean.R398.flipColors]

theorem central_stop_in {U : Set Site} (s t : Bool) (board : boxAround z (35*h) ⊆ U)
    (yes : ω ∈ centre z h) :
    ∃ x ∈ boxAround (stop z h s t) h, Walk (({w | update ω z (!s) w = !s} ∩ U)) z x := by
  have arm : orientConfig s t (paint s (shiftConfig z ω)) ∈ spoke h (34*h) := by
    cases s <;> cases t
    · exact yes.1.1
    · exact yes.1.2
    · exact yes.2.1
    exact yes.2.2
  obtain ⟨a,b,step,endpt,P⟩ := arm
  let V := {q | z+q ∈ ({w | update ω z (!s) w = !s} ∩ U)}
  have way : Walk V (orientSite s t a) (orientSite s t b) := by
    apply P.orient_of_mapsTo
    rintro q ⟨⟨col,l,b,r,e⟩,ne⟩
    have nz : z + orientSite s t q ≠ z := by
      rw [Ne,add_eq_left,← orientSite_zero s t]
      exact fun he => ne ((orientSite_involutive s t).injective he)
    have bit : orientSite s t q ∈ openSites (paint s (shiftConfig z ω)) := col
    refine ⟨?_,board ?_⟩
    · change update _ _ _ _ = _
      rw [update_of_ne nz]
      exact (paint_colour (ω:=shiftConfig z ω) (x:=orientSite s t q)).mp bit
    change latticeDist z (z+orientSite s t q) ≤ 35*h
    rw [latticeDist,add_sub_cancel_left,siteRadius_orientSite,siteRadius]
    omega
  have start : adjacent 0 (orientSite s t a) := by
    simpa only [orientSite_zero] using adjacent_orientSite step s t
  have zero : (0 : Site) ∈ V := by
    change z+0 ∈ ({w | update ω z (!s) w = !s} ∩ U)
    rw [add_zero]
    exact ⟨update_self _ _ _,board (by simp [boxAround,latticeDist_self])⟩
  have full := ((Walk.refl zero).tail start way.1).trans way
  refine ⟨z+orientSite s t b,?_,?_⟩
  · have v := P.target_mem.1.2.2.2
    change latticeDist (z+orientSite s t (↑(34*h:ℕ),0)) (z+orientSite s t b) ≤ h
    rw [latticeDist_add_left,latticeDist_orientSite]
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]
    omega
  simpa only [add_zero] using full.add_left (V:=({w | update ω z (!s) w = !s} ∩ U)) z (fun _ hx => hx)

namespace Inward
variable (P : Inward n z R m h N u)

private theorem side_arm (rp : 0 < R) (hp : 3 ≤ h)
    (board : boxAround z (35*h) ⊆ axisRectangle 0 0 n n)
    (yes : ω ∈ anchored n z R m h u ∩ centre z h) (s t : Bool)
    (ok : paint s ω ∈ linked (P.nodes s t) h) :
    ∃ a, face n s t a ∧ Walk (forcedSites n z ω s) a z := by
  obtain ⟨A,near⟩ := yes.1
  let a := A.wall s t
  let c := stop z h s (P.slot s t)
  let U := axisRectangle 0 0 n n \ {z}
  let V := openSites (paint s ω) ∩ U
  let W := forcedSites n z ω s
  have sub : V ⊆ W := by
    rintro x ⟨bit,mem,nz⟩
    refine ⟨?_,mem⟩
    change update _ _ _ _ = _
    rw [update_of_ne (show x ≠ z from nz)]
    exact paint_colour.mp bit
  have init : Walk V a (A.hit s t) := by
    apply (A.road s t).mono
    intro x hx
    refine ⟨paint_colour.mpr (A.colour s t x hx),A.board s t hx,?_⟩
    intro eq
    have out := A.outer s t hx
    rw [show x = z from eq] at out
    rcases out with hit|far
    · have h := A.edge s t
      rw [←hit,latticeDist_self] at h
      omega
    exact far (by simp [boxAround,latticeDist_self])
  have off : a ∉ tube (P.nodes s t) h := P.away s t a (A.side s t)
  obtain ⟨y,hy,toY⟩ := linked_transfer hp (P.room s t) off (P.way s t) (near s t) init ok
  obtain ⟨x,hx,toX⟩ := central_stop_in s (P.slot s t) board yes.2
  have hopC := mem_iInter₂.mp ok c (P.last s t)
  obtain ⟨Q,openQ⟩ := hopC.1
  have big : 20 ≤ 8*h := by omega
  have band : boxAround c (8*h) ⊆ tube (P.nodes s t) h := fun _ hq =>
    mem_iUnion₂.mpr ⟨c,P.last s t,(show latticeDist _ _ ≤ 8*h from hq).trans (by omega)⟩
  have ain : a ∉ Q.inside := fun ha => off (band (Q.inside_subset_box ha))
  have zin : z ∉ Q.inside := fun hz =>
    (P.room s t (band (Q.inside_subset_box hz))).2 rfl
  have xin : x ∈ Q.inside := Q.inner_box_inside big
    ((show latticeDist _ _ ≤ h from hx).trans (by omega))
  have yin : y ∈ Q.inside := Q.inner_box_inside big
    ((show latticeDist _ _ ≤ h from hy).trans (by omega))
  obtain ⟨i,hi,toI⟩ := hit_annular_boundary Q toY.symm yin ain
  obtain ⟨j,hj,toJ⟩ := hit_annular_boundary Q toX.symm xin zin
  have link : Walk W i j := (Q.val.walk_vertices hi hj).mono (by
    intro w hw
    exact sub ⟨openQ hw,P.room s t (band (Q.boundary_subset_box hw))⟩)
  exact ⟨a,A.side s t,(((toY.trans toI).mono sub).trans link).trans (toX.trans toJ).symm⟩

theorem pivotal (np : 0 < n) (rp : 0 < R) (hp : 3 ≤ h)
    (board : boxAround z (35*h) ⊆ axisRectangle 0 0 n n)
    (yes : ω ∈ anchored n z R m h u ∩ centre z h)
    (ok : ∀ s t, paint s ω ∈ linked (P.nodes s t) h) :
    pivotalRect n n z ω := by
  have span (s : Bool) : ∃ a b, face n s true a ∧ face n s false b ∧
      Walk (forcedSites n z ω s) a b := by
    obtain ⟨a,ha,pa⟩ := P.side_arm rp hp board yes s true (ok _ _)
    obtain ⟨b,hb,pb⟩ := P.side_arm rp hp board yes s false (ok _ _)
    exact ⟨a,b,ha,hb,pa.trans pb.symm⟩
  constructor
  · obtain ⟨a,b,ha,hb,w⟩ := span false
    exact ⟨a,b,ha,by simpa [face] using hb,w⟩
  rintro ⟨a,b,ha,hb,path⟩
  obtain ⟨c,d,hc,hd,w⟩ := span true
  obtain ⟨x,hx,hy⟩ := face_meet (s:=false) np ha (by simpa [face] using hb) hc hd
    inter_subset_right inter_subset_right path w
  exact Bool.false_ne_true (hy.1.symm.trans hx.1)

end Inward
#print axioms Inward.pivotal
end KiwiLean.R404.Triangular.Nolin.Gates

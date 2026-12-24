import KiwiLean.R404.FiveMaintain
import KiwiLean.R404.ExteriorMesh
import KiwiLean.R404.TriangularShortcutClosedArms

/-! Join each exterior walk to a common pivotal, retaining both disjoint
continuations to the positive horizontal side. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set Function RectPivotal Nolin.Gates
open scoped Classical

variable {n R m h N : ℕ} {u : Fin 5 → Site} {z x : Site} (P : Branch z R m h N u)
  {ω : Config}

private def forced (ω : Config) (x : Site) (b : Bool) (U : Set Site) :=
  {w | update ω x b w = b} ∩ U

private theorem Branch.attach (hp : 3 ≤ h) (large : 100*h ≤ R)
    (board : boxAround z (2*R) ⊆ axisRectangle 0 0 n n)
    (hx : x ∈ boxAround z h) (core : ω ∈ centre x h)
    (A : Outer n z R m ω) (i j : Fin 5) (col : kind i = kind j)
    (near : A.hit i ∈ boxAround (u j) h)
    (ok : paint (!(kind j)) ω ∈ linked (P.nodes j) h) :
    ∃ a, Walk (forced ω x (kind i) (boxAround z (2*R))) x a ∧
      Walk (A.region i) a (A.wall i) := by
  let s := !(kind j)
  let c := stop z h s (corner j)
  let U := boxAround z (2*R) \ boxAround z h
  let V := openSites (paint s ω) ∩ U
  let W := forced ω x (kind i) (boxAround z (2*R))
  have eq : (!s) = kind i := by simp [s,col]
  have sub : V ⊆ W := by
    rintro y ⟨bit,mem,nz⟩
    refine ⟨?_,mem⟩
    change update _ _ _ _ = _
    rw [update_of_ne (show y ≠ x from fun e => nz (e.symm ▸ hx))]
    exact (paint_colour.mp bit).trans eq
  have far := face_far_box board (A.side i)
  obtain ⟨a,da,cut⟩ := walk_first_hit_radius_prefix (A.road i).symm
    (show latticeDist z (A.hit i) ≤ R+20*h by rw [A.edge]; omega)
    (show ¬latticeDist z (A.wall i) ≤ R+20*h by omega)
  have link : Walk (A.region i) a (A.wall i) :=
    (cut.symm.mono inter_subset_left).trans (A.road i).symm
  have room : tube (P.nodes j) h ⊆ U := by
    intro w hw
    refine ⟨?_,(P.room j hw).2⟩
    have d : latticeDist z w ≤ R+9*h := (P.room j hw).1
    exact d.trans (by omega)
  have off : a ∉ tube (P.nodes j) h := by
    intro hit
    have d : latticeDist z a ≤ R+9*h := (P.room j hit).1
    omega
  have init : Walk V a (A.hit i) := by
    apply cut.symm.mono
    rintro w ⟨hw,bd⟩
    refine ⟨paint_colour.mpr ((A.colour i w hw).trans eq.symm),?_,?_⟩
    · exact (show latticeDist z w ≤ R+20*h from bd).trans (by omega)
    intro small
    have d : latticeDist z w ≤ h := small
    rcases A.outer i hw with e|out
    · rw [e,A.edge] at d
      omega
    exact out (d.trans (by omega))
  obtain ⟨y,hy,toY⟩ := linked_transfer hp room off (P.way j) near init ok
  have dz : latticeDist z x ≤ h := hx
  have cent : boxAround x (35*h) ⊆ boxAround z (2*R) := by
    intro w hw
    have d : latticeDist x w ≤ 35*h := hw
    exact (latticeDist_triangle z x w).trans (by omega)
  obtain ⟨b,hb,toB⟩ := central_stop_in s (corner j) cent core
  rw [eq] at toB
  have db : latticeDist c b ≤ 2*h := by
    have e : latticeDist c (stop x h s (corner j)) ≤ h := by
      simpa only [c,stop,latticeDist,add_sub_add_right_eq_sub] using dz
    exact (latticeDist_triangle c (stop x h s (corner j)) b).trans
      ((Nat.add_le_add e (show latticeDist _ _ ≤ h from hb)).trans (by omega))
  have hopC := mem_iInter₂.mp ok c (P.last j)
  obtain ⟨Q,openQ⟩ := hopC.1
  have big : 20 ≤ 8*h := by omega
  have band : boxAround c (8*h) ⊆ tube (P.nodes j) h := fun _ hq =>
    mem_iUnion₂.mpr ⟨c,P.last j,(show latticeDist _ _ ≤ 8*h from hq).trans (by omega)⟩
  have ain : a ∉ Q.inside := fun ha => off (band (Q.inside_subset_box ha))
  have xin : x ∉ Q.inside := fun hz => (room (band (Q.inside_subset_box hz))).2 hx
  have bin : b ∈ Q.inside := Q.inner_box_inside big (db.trans (by omega))
  have yin : y ∈ Q.inside := Q.inner_box_inside big
    ((show latticeDist _ _ ≤ h from hy).trans (by omega))
  obtain ⟨v,hv,toV⟩ := hit_annular_boundary Q toY.symm yin ain
  obtain ⟨w,hw,toW⟩ := hit_annular_boundary Q toB.symm bin xin
  have bridge : Walk W w v := (Q.val.walk_vertices hw hv).mono (by
    intro q hq
    exact sub ⟨openQ hq,room (band (Q.boundary_subset_box hq))⟩)
  exact ⟨a,((toB.trans toW).trans bridge).trans ((toY.trans toV).mono sub).symm,link⟩

theorem Branch.twin (hp : 3 ≤ h) (large : 100*h ≤ R)
    (board : boxAround z (2*R) ⊆ axisRectangle 0 0 n n) {ω : Config}
    (yes : ω ∈ landing n z R m h u ∩ nucleus z h)
    (ok : ∀ i, paint (!(kind i)) ω ∈ linked (P.nodes i) h) :
    ω ∈ Five.twin n z (2*R) := by
  obtain ⟨⟨A,π,perm,near⟩,x,hx,op,core⟩ := yes
  have arm (i : Fin 5) : ∃ a, Walk (forced ω x (kind i) (boxAround z (2*R))) x a ∧
      Walk (A.region i) a (A.wall i) := by
    have e := perm (π.symm i)
    have f := near (π.symm i)
    rw [π.apply_symm_apply] at e f
    exact P.attach hp large board hx core A i (π.symm i) e f (ok _)
  let W (b) := forced ω x b (axisRectangle 0 0 n n)
  have path (i : Fin 5) : Walk (W (kind i)) x (A.wall i) := by
    obtain ⟨a,init,tail⟩ := arm i
    refine (init.mono (inter_subset_inter_right _ board)).trans (tail.mono ?_)
    intro y hy
    refine ⟨?_,A.board i hy⟩
    have out : y ≠ x := by
      intro e
      subst y
      have d : latticeDist z x ≤ h := hx
      rcases A.outer _ hy with t|big
      · rw [t,A.edge] at d
        omega
      exact big (d.trans (by omega))
    change update _ _ _ _ = _
    rw [update_of_ne out]
    exact A.colour i y hy
  have pos : 0 < n := by
    have a := board (a:=(z.1-2*R,z.2)) (by rw [boxAround_eq_prod]; exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩)
    have b := board (a:=(z.1+2*R,z.2)) (by rw [boxAround_eq_prod]; exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩)
    simp only [axisRectangle,mem_prod,mem_Icc,zero_add] at a b
    omega
  have piv : pivotalRect n n x ω := by
    constructor
    · exact ⟨A.wall 4,A.wall 1,A.side 4,by simpa [face,kind,corner] using A.side 1,
        (path 4).symm.trans (path 1)⟩
    rintro ⟨a,b,ha,hb,cross⟩
    have dark : Walk (W false) (A.wall 0) (A.wall 3) := (path 0).symm.trans (path 3)
    obtain ⟨y,hy,gy⟩ := face_meet (s:=false) pos ha (by simpa [face] using hb)
      (A.side 0) (A.side 3) inter_subset_right inter_subset_right cross dark
    exact Bool.false_ne_true (gy.1.symm.trans hy.1)
  obtain ⟨a,pa,qa⟩ := arm 1
  obtain ⟨b,pb,qb⟩ := arm 2
  have sub : forced ω x true (boxAround z (2*R)) ⊆ openSites ω ∩ boxAround z (2*R) := by
    intro w hw
    refine ⟨?_,hw.2⟩
    have eq : update ω x true = ω := by rw [←op,update_eq_self]
    exact (congrFun eq w).symm.trans hw.1
  exact ⟨x,(show latticeDist z x ≤ h from hx).trans (by omega),op,piv,
    A.region 1,A.region 2,a,b,A.wall 1,A.wall 2,
    fun y hy => ⟨A.colour 1 y hy,A.board 1 hy⟩,
    fun y hy => ⟨A.colour 2 y hy,A.board 2 hy⟩,A.separate,
    pa.mono sub,pb.mono sub,qa,qb,A.side 1,A.side 2⟩

#print axioms Branch.twin
end KiwiLean.R404.Triangular.Five

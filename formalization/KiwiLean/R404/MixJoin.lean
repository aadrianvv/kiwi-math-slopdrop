import KiwiLean.R404.MixTrack

/-! # Deterministic gluing along four separated routes -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open Five GPSLocal
variable {R Q T m l h N : ℕ} {u v : Fin 4 → Site} {ω ν : Config}
  (P : Span R Q m l h N u v) (A : Base R m h u ω) (B : Crown Q T l h v ω)
open RectPivotal

namespace Span

def corridor (i : Fin 4) := openSites (paint (!(dye i)) ω) ∩ P.track A B i

theorem tone {i : Fin 4} {x : Site} :
    x ∈ openSites (paint (!(dye i)) ω) ↔ ω x = dye i := by
  rw [paint_colour,Bool.not_not]

theorem attach (rp : 2 ≤ R) (qt : 2*Q ≤ T) (hp : 3 ≤ h)
    (i : Fin 4) (ok : paint (!(dye i)) ω ∈ linked (P.nodes i) h) :
    ∃ z, latticeDist 0 z = T ∧
      Walk (P.corridor A B i) (neighbor (A.A.direction (A.σ i))) z := by
  let a := neighbor (A.A.direction (A.σ i))
  let W := P.corridor A B i
  have room : tube (P.nodes i) h ⊆ P.track A B i := subset_union_left.trans subset_union_right
  have low : latticeDist 0 a ≤ 1 := adjacent_latticeDist_le_one (neighbor_adjacent _)
  have off : a ∉ tube (P.nodes i) h := fun ha => (P.range _ _ ha).1.not_ge (by omega)
  have init : A.A.region (A.σ i) ⊆ W :=
    fun z hz => ⟨tone.mpr ((A.A.colored _ _ hz).2.trans (A.matching _)),Or.inl hz⟩
  obtain ⟨y,hy,toY⟩ := linked_transfer hp room off (P.way i) (A.P.near i)
    ((A.land i).mono init) ok
  let c := P.dest i
  obtain ⟨z,far,road⟩ := B.land i
  let b := cyclic Q (B.P.key i)
  have close : latticeDist c b ≤ 2*h := by
    apply (latticeDist_triangle c (v i) b).trans
    rw [latticeDist_comm c (v i)]
    exact (Nat.add_le_add (P.close i) (B.P.near i)).trans (by omega)
  have tail : B.trace i ⊆ W := fun x hx => ⟨tone.mpr (B.colored i x hx),Or.inr (Or.inr hx)⟩
  have toB : Walk W z b := road.mono tail
  have hopC := mem_iInter₂.mp ok c (P.last i)
  obtain ⟨D,openD⟩ := hopC.1
  have big : 20 ≤ 8*h := by omega
  have band : boxAround c (8*h) ⊆ tube (P.nodes i) h := fun _ hq =>
    mem_iUnion₂.mpr ⟨c,P.last i,(show latticeDist _ _ ≤ 8*h from hq).trans (by omega)⟩
  have ain : a ∉ D.inside := fun ha => off (band (D.inside_subset_box ha))
  have zout : z ∉ D.inside := fun hz =>
    (P.range i z (band (D.inside_subset_box hz))).2.not_ge (by omega)
  have bin : b ∈ D.inside := D.inner_box_inside big (close.trans (by omega))
  have yin : y ∈ D.inside := D.inner_box_inside big
    ((show latticeDist _ _ ≤ h from hy).trans (by omega))
  obtain ⟨x,hx,toX⟩ := hit_annular_boundary D toY.symm yin ain
  obtain ⟨w,hw,toW⟩ := hit_annular_boundary D toB.symm bin zout
  have link : Walk W x w := (D.val.walk_vertices hx hw).mono (V:=W)
    (fun _ hz => ⟨openD hz,room (band (D.boundary_subset_box hz))⟩)
  exact ⟨z,far,((toY.trans toX).trans link).trans (toB.trans toW).symm⟩

include A B in
theorem join (rp : 2 ≤ R) (rq : R < Q) (qt : 2*Q ≤ T) (hp : 3 ≤ h)
    (ok : ∀ i, paint (!(dye i)) ω ∈ linked (P.nodes i) h) : ω ∈ frozen 0 0 T := by
  let V := fun i => P.corridor A B (A.σ.symm i)
  have sub (i) : V i ⊆ boxAround 0 T \ {0} :=
    inter_subset_right.trans (P.range_track A B (by omega) rq qt _)
  apply (frozen_center ..).mpr
  apply (at_origin ..).mpr
  refine ⟨⟨A.A.direction,A.A.ordered,A.A.first,V,?_,?_,?_⟩,fun i => (sub i).trans sdiff_subset⟩
  · intro i j ne
    exact (P.tracks A B rq (A.σ.symm.injective.ne ne)).mono inter_subset_right inter_subset_right
  · intro i x hx
    have eq := A.matching (A.σ.symm i)
    rw [Equiv.apply_symm_apply] at eq
    exact ⟨(sub i hx).2,(tone.mp hx.1).trans eq.symm⟩
  intro i
  have h := P.attach A B rp qt hp _ (ok (A.σ.symm i))
  rw [Equiv.apply_symm_apply] at h
  exact h

end Span
#print axioms Span.join
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge

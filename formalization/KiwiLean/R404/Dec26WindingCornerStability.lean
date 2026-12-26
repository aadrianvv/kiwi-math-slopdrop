import KiwiLean.R404.Dec26ContourTrueArms
import KiwiLean.R404.Dec25CorridorSeamCorners
/-! Full field, same actual sample. The finitely many places where a
seam meets the wired board or a hole may be edited simultaneously at
ONE ordinary arm cost per exceptional point. The deterministic exterior
is left intact, never charged as part of a coloured arm. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem winding_mono {S T:Set Site}{x y:Site}(h:S⊆T):
    WindingEvent S x y→WindingEvent T x y:=
  fun ⟨a,p,ins,k⟩=>⟨a,p,fun z hz=>h (ins z hz),k⟩

theorem priced_corner_free {ι:Type*}(D:Rect)(W U:Set Site)(d r h:ℕ)(c:ι→Site)
    (wide:4*(d:ℤ)<D.xhi-D.xlo)(tall:4*(d:ℤ)<D.yhi-D.ylo)(gap:r+h≤d)
    {x y:Site}(hx:x∈D.sites)(hy:y∈D.sites)
    (clearTips:∀u∈W,2*d<latticeDist u x ∧ 2*d<latticeDist u y)
    (contained:W⊆U)
    (arm:CornerClear U (fun i=>boxAround (c i) r) (fun i=>boxAround (c i) h)):
    let C:=(D.grow 1).sites \ D.sites
    WindingEvent (C∪W) x y ↔ WindingEvent (C∪{z∈W|∀i,z∉boxAround (c i) r}) x y:=by
  constructor
  · intro event
    have old:=(winding_pruned_to_true_arms D W d wide tall hx hy clearTips).mp event
    apply winding_mono _ old
    intro z hz
    rcases hz with hh|long
    · exact Or.inl hh
    refine Or.inr ⟨long.1,?_⟩
    intro i atCorner
    obtain ⟨v,far,raw⟩:=true_arm_of_long_part long
    have d1:=latticeDist_triangle z (c i) v
    rw [latticeDist_comm z (c i)] at d1
    have small:latticeDist (c i) z≤r:=atCorner
    have out:v∉boxAround (c i) h:=by
      intro yes
      have inside:latticeDist (c i) v≤h:=yes
      omega
    exact arm i ⟨z,atCorner,v,out,raw.mono contained⟩
  apply winding_mono
  intro z hz
  exact hz.elim Or.inl (fun w=>Or.inr w.1)

theorem simultaneous_corner_stability {ι:Type*}(D:Rect)(W W' U:Set Site)(d r h:ℕ)(c:ι→Site)
    (wide:4*(d:ℤ)<D.xhi-D.xlo)(tall:4*(d:ℤ)<D.yhi-D.ylo)(gap:r+h≤d)
    {x y:Site}(hx:x∈D.sites)(hy:y∈D.sites)
    (tips:∀u∈W∪W',2*d<latticeDist u x ∧ 2*d<latticeDist u y)
    (sub:W∪W'⊆U)
    (same:∀z,(∀i,z∉boxAround (c i) r)→(z∈W↔z∈W'))
    (clear:CornerClear U (fun i=>boxAround (c i) r) (fun i=>boxAround (c i) h)):
    let C:=(D.grow 1).sites \ D.sites
    WindingEvent (C∪W) x y ↔ WindingEvent (C∪W') x y:=by
  dsimp only
  have left:=priced_corner_free D W U d r h c wide tall gap hx hy (fun u m=>tips u (Or.inl m))
      (fun _ m=>sub (Or.inl m)) clear
  have right:=priced_corner_free D W' U d r h c wide tall gap hx hy (fun u m=>tips u (Or.inr m))
      (fun _ m=>sub (Or.inr m)) clear
  dsimp only at left right
  rw [left,right]
  have eq:{z∈W|∀i,z∉boxAround (c i) r}={z∈W'|∀i,z∉boxAround (c i) r}:=by
    ext z
    constructor
    · rintro ⟨w,off⟩;exact ⟨(same z off).mp w,off⟩
    rintro ⟨w,off⟩;exact ⟨(same z off).mpr w,off⟩
  rw [eq]

#print axioms simultaneous_corner_stability
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

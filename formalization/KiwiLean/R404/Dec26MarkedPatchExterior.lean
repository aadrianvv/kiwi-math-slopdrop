import KiwiLean.R404.Dec25CorridorMeasurableCross
import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R398.CardyBoxLayer

/-! Any crossing changed by deleting a finite family of disjoint small
marked boxes forces an ordinary arm on the *outside* of one box. The two
terminals need not avoid the marks: either one can be inside a box,
provided the same enlarged box does not meet both terminals. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.MarkedEditing
open Set MeasureTheory RimRead KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical

def patches (C:Finset Site)(a:ℕ):Set Site:=⋃i∈C,boxAround i a
def shadows (C:Finset Site)(a b:ℕ):Set Site:=⋃i∈C,boxLayer i (a+1) b
def escaped (C:Finset Site)(a b:ℕ):Set Config:=⋃i∈C,(BoxArm i (a+1) b∪BoxArmBlack i (a+1) b)

theorem patches_finite (C:Finset Site)(a:ℕ):(patches C a).Finite:=
  C.finite_toSet.biUnion (fun i _=>finite_boxAround i a)

theorem shadows_finite (C:Finset Site)(a b:ℕ):(shadows C a b).Finite:=
  C.finite_toSet.biUnion (fun i _=>boxLayer.finite i (a+1) b)

theorem patches_disjoint_shadows {C:Finset Site}{a b:ℕ}
    (sp:∀i∈C,∀j∈C,i≠j→a+(b+1)<latticeDist i j):
    Disjoint (patches C a) (shadows C a b):=by
  apply disjoint_left.mpr
  intro z inside shell
  obtain ⟨i,hi,hin⟩:=mem_iUnion₂.mp inside
  obtain ⟨j,hj,hlo,hhi⟩:=mem_iUnion₂.mp shell
  change latticeDist i z≤a at hin
  change a+1≤latticeDist j z at hlo
  change latticeDist j z≤b+1 at hhi
  by_cases eq:i=j
  · subst j;omega
  have far:=sp i hi j hj eq
  have tri:=latticeDist_triangle i z j
  rw [latticeDist_comm z j] at tri
  omega

theorem escaped_exterior {C:Finset Site}{a b:ℕ}(ab:a+1≤b):
    ReadsColors (shadows C a b) (escaped C a b):=by
  intro u v eq
  have one (i:Site)(hi:i∈C):(u∈BoxArm i (a+1) b ∪ BoxArmBlack i (a+1) b) ↔
      v∈BoxArm i (a+1) b ∪ BoxArmBlack i (a+1) b:=by
    have same:EqOn u v (boxLayer i (a+1) b):=fun _ h=>eq (mem_iUnion₂.mpr ⟨i,hi,h⟩)
    exact or_congr (boxArm_local i ab (fun _ h=>same h))
      (boxArm_local i ab (ω:=flipColors u) (ν:=flipColors v) (fun _ h=>congrArg Bool.not (same h)))
  constructor
  · intro h
    obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨i,hi,(one i hi).mp hx⟩
  intro h
  obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp h
  exact mem_iUnion₂.mpr ⟨i,hi,(one i hi).mpr hx⟩

private theorem hit_escape {u:Config}{D:Set Site}{q z c:Site}{a b:ℕ}{σ:Bool}
    (qin:q∈boxAround c a)(zout:z∉boxAround c b)(p:Walk (D∩{v|u v=σ}) q z):
    u∈BoxArm c (a+1) b ∪ BoxArmBlack c (a+1) b:=by
  have q':q∈boxAround c (a+1):=(show latticeDist c q≤a from qin).trans (Nat.le_succ _)
  cases σ with
  | true =>exact Or.inl ⟨q,q',z,zout,p.mono (fun _ h=>h.2)⟩
  | false =>
    apply Or.inr
    refine ⟨q,q',z,zout,p.mono ?_⟩
    intro w h
    change (!u w)=true
    rw [show u w=false from h.2];rfl

theorem punctured_read_exact {C:Finset Site}{a b:ℕ}{D P Q:Set Site}{σ:Bool}{u:Config}
    (far:∀i∈C,∀x∈P,∀y∈Q,x∉boxAround i b ∨ y∉boxAround i b)
    (clean:u∉escaped C a b):u∈colourCross D P Q σ ↔ u∈colourCross (D\patches C a) P Q σ:=by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    rcases path.avoids_or_visits (D:=patches C a) with free|⟨q,near,approach⟩
    · refine ⟨x,hx,y,hy,?_⟩
      change Walk ((D\patches C a) ∩ {v|u v=σ}) x y
      apply free.mono
      intro z h; exact ⟨⟨h.1.1,h.2⟩,h.1.2⟩
    obtain ⟨i,hi,qin⟩:=mem_iUnion₂.mp near
    exfalso;apply clean;apply mem_iUnion₂.mpr;refine ⟨i,hi,?_⟩
    rcases far i hi x hx y hy with left|right
    · exact hit_escape qin left approach.symm
    exact hit_escape qin right (approach.symm.trans path)
  rintro ⟨x,hx,y,hy,p⟩
  refine ⟨x,hx,y,hy,?_⟩
  change Walk (D ∩ {v|u v=σ}) x y
  apply p.mono
  intro z h;exact ⟨h.1.1,h.2⟩

theorem distant_banks {C:Finset Site}{b:ℕ}{P Q:Set Site}
    (bank:∀x∈P,∀y∈Q,2*b<latticeDist x y):
    ∀i∈C,∀x∈P,∀y∈Q,x∉boxAround i b ∨ y∉boxAround i b:=by
  intro i _ x px y qy
  by_contra! h
  have xx:latticeDist i x≤b:=h.1
  have yy:latticeDist i y≤b:=h.2
  have tri:=latticeDist_triangle x i y
  rw [latticeDist_comm x i] at tri
  have ne:=bank x px y qy
  omega

#print axioms punctured_read_exact
#print axioms escaped_exterior
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.MarkedEditing
end

import KiwiLean.R404.TriangularRectRusso

/-! Literal four colored arms from neighbors of an unexamined site to their
assigned sides of a square. These are ordinary paths in the unmodified
configuration; no pivotality, correlation-length estimate or derivative is
included in the definition. Forcing the omitted tile makes the two white
arms a horizontal crossing, or the two black arms a vertical obstruction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Set Function MeasureTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical

def sideArm (n:ℕ) (x y:Site) (ω:Config) (color:Bool):Prop:=
  ∃u:Site, adjacent x u ∧ Walk {z|z∈axisRectangle 0 0 n n ∧ z≠x ∧ ω z=color} u y

def landedSides (n:ℕ) (x:Site):Set Config:={ω|x∈axisRectangle 0 0 n n ∧
  ∃l r b t:Site,l.1=0 ∧ r.1=(n:ℤ) ∧ b.2=0 ∧ t.2=(n:ℤ) ∧
    sideArm n x l ω true ∧ sideArm n x r ω true ∧
    sideArm n x b ω false ∧ sideArm n x t ω false}

private theorem sideArm.force {n:ℕ} {x y:Site} {ω:Config} {c:Bool}
    (inside:x∈axisRectangle 0 0 n n) (arm:sideArm n x y ω c):
    Walk ({z|update ω x c z=c} ∩ axisRectangle 0 0 n n) x y:=by
  obtain ⟨u,adj,path⟩:=arm
  have add : {z|z∈axisRectangle 0 0 n n ∧ z≠x ∧ ω z=c} ⊆
      {z|update ω x c z=c} ∩ axisRectangle 0 0 n n:=by
    rintro z ⟨rect,ne,bit⟩
    exact ⟨(update_of_ne ne _ _).trans bit,rect⟩
  have hx:x∈{z|update ω x c z=c} ∩ axisRectangle 0 0 n n:=⟨update_self _ _ _,inside⟩
  exact ((Walk.refl hx).tail adj (add path.1)).trans (path.mono add)

theorem landedSides_subset_pivotal {n:ℕ} (np:0<n) (x:Site):
    landedSides n x ⊆ {ω|pivotalRect n n x ω}:=by
  rintro ω ⟨inside,l,r,b,t,hl,hr,hb,ht,L,R,B,T⟩
  have white:=((sideArm.force inside L).symm).trans (sideArm.force inside R)
  have dark:=((sideArm.force inside B).symm).trans (sideArm.force inside T)
  refine ⟨⟨l,r,hl,by simpa only [zero_add] using hr,white⟩,?_⟩
  rintro ⟨a,d,ha,hd,W⟩
  obtain ⟨k,openWalk,shutWalk⟩:=perpendicular_walks_meet np inter_subset_right inter_subset_right
    ha hd hb (by simpa only [zero_add] using ht) W dark
  have P:update ω x false k=true:=openWalk.target_mem.1
  have Q:update ω x false k=false:=shutWalk.target_mem.1
  exact Bool.false_ne_true (Q.symm.trans P)

theorem landed_probability_le_pivotal (p:Icc (0:ℝ) 1) {n:ℕ} (np:0<n) (x:Site):
    (siteLaw p).real (landedSides n x)≤rectPivotalProbability p n n x:=
  measureReal_mono (landedSides_subset_pivotal np x) (measure_ne_top _ _)

#print axioms landedSides_subset_pivotal
#print axioms landed_probability_le_pivotal
end KiwiLean.R404.Triangular.Nolin
end

import KiwiLean.R404.Dec23PhysicalPolychromatic
import Mathlib.Data.Fin.Tuple.Sort

/-! Nolin §2: actual two-rhombus annuli in the triangular-lattice basis.
Words are read counterclockwise, up to cyclic rotation. -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip

/-- Bottom, right, top, left around the literal inner rhombus. Corners
have one value, and no tie can occur for different contacts. -/
def rimKey (r:ℕ) (x:Site) : ℤ :=
  if x.2= -(r:ℤ) then x.1+r else if x.1=r then 3*(r:ℤ)+x.2
  else if x.2=r then 5*(r:ℤ)-x.1 else 7*(r:ℤ)-x.2

private theorem rim_coordinate {x y:ℤ} {r:ℕ} (h:max x.natAbs y.natAbs=r) :
    -(r:ℤ)≤x ∧ x≤r ∧ -(r:ℤ)≤y ∧ y≤r ∧ (x= -(r:ℤ) ∨ x=r ∨ y= -(r:ℤ) ∨ y=r) := by
  omega

theorem rimKey_inj (r:ℕ) : InjOn (rimKey r) {x:Site|siteRadius x=r} := by
  rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ h
  have H:=rim_coordinate (show max x.natAbs y.natAbs=r from h₁)
  have J:=rim_coordinate (show max u.natAbs v.natAbs=r from h₂)
  dsimp only [rimKey] at h
  apply Prod.ext <;> dsimp only
  all_goals split_ifs at h <;> omega

abbrev MixedWord (j:ℕ) := {w:Fin j→Bool // (∃i,w i=true) ∧ (∃i,w i=false)}

structure Witness {j:ℕ} (w:MixedWord j) (s t:ℕ) (ω:Config) where
  rot : Equiv.Perm (Fin j)
  cyclic : ∃k:ℕ,∀i:Fin j,(rot i).val=(i.val+k)%j
  V : Fin j→Set Site
  x : Fin j→Site
  y : Fin j→Site
  separate : Pairwise (Disjoint on V)
  inner : ∀i,siteRadius (x i)=s
  outer : ∀i,siteRadius (y i)=t
  order : StrictMono (fun i=>rimKey s (x i))
  subset : ∀i,∀q∈V i,s≤siteRadius q ∧ siteRadius q≤t ∧ ω q=w.val (rot i)
  walk : ∀i,Walk (V i) (x i) (y i)

def event {j:ℕ} (w:MixedWord j) (s t:ℕ) : Set Config := {ω|Nonempty (Witness w s t ω)}

theorem measurable {j:ℕ} (w:MixedWord j) (s t:ℕ) : MeasurableSet (event w s t) := by
  apply ReadsColors.measurableSet (S:=boxAround 0 t) _ (finite_boxAround 0 t)
  intro ω ν eq
  have changeColors {ω ν:Config} (same:EqOn ω ν (boxAround 0 t)) (H:ω∈event w s t) : ν∈event w s t := by
    obtain ⟨a⟩:=H
    refine ⟨{ a with subset := ?_ }⟩
    intro i q hq
    obtain ⟨ha,hb,hc⟩:=a.subset i q hq
    have mem:q∈boxAround 0 t := by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using hb
    exact ⟨ha,hb,(same mem).symm.trans hc⟩
  exact ⟨changeColors eq,changeColors eq.symm⟩

private theorem trim {U:Set Site} {z a b:Site} {s:ℕ} (w:Walk U a b)
    (start:a∈boxAround z s) (last:s<latticeDist z b) :
    ∃x,latticeDist z x=s ∧ Walk (U ∩ {v|s≤latticeDist z v}) x b := by
  let D:={v | s<latticeDist z v}
  rcases w.symm.stay_or_first_exit (D:=D) last with stay|⟨u,v,cut,edge,hv,out⟩
  · exact ((not_lt_of_ge (show latticeDist z a≤s from start)) (show s<latticeDist z a from stay.target_mem.2)).elim
  · have hu:s<latticeDist z u:=cut.target_mem.2
    have hv':latticeDist z v≤s:=le_of_not_gt out
    have step := (latticeDist_triangle z v u).trans (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
    have eq:latticeDist z v=s := by omega
    have pre : Walk (U ∩ {v|s≤latticeDist z v}) b u :=
      cut.mono (inter_subset_inter Subset.rfl (fun _ hz=>(show s<latticeDist z _ from hz).le))
    exact ⟨v,eq,(pre.tail edge ⟨hv,eq.ge⟩).symm⟩

theorem word_of_bundle {j:ℕ} {ι:Type*} (e:Fin j≃ι) {ω:Config} {z:Site} {s t:ℕ}
    (lt:s<t) (C:ι→Set Site) (W:ColorArmBundle ι C z s t)
    (col:ι→Bool) (white:∃i,col i=true) (black:∃i,col i=false)
    (color:∀i,∀v∈C i, ω v=col i) :
    ∃w:MixedWord j, shiftConfig z ω ∈ event w s t := by
  have clips(i:Fin j):∃x,latticeDist z x=s ∧
      Walk (W.region (e i) ∩ {v|s≤latticeDist z v}) x (W.target (e i)) :=
    trim (W.walk _) (W.starts _) (by rw [W.ends]; exact lt)
  choose x radius path using clips
  let near (i:Fin j):=-z+x i
  have eq(v:Site):siteRadius (-z+v)=latticeDist z v := by
    simp only [latticeDist,sub_eq_add_neg,add_comm (-z) v]
  have source(i:Fin j):siteRadius (near i)=s := (eq _).trans (radius i)
  have inj:Injective near := by
    intro i k same
    have xeq:x i=x k := add_left_cancel same
    by_contra hi
    have ii := (path i).1.1
    have kk := (path k).1.1
    exact Set.disjoint_left.mp (W.disjoint (e.injective.ne hi)) ii (xeq.symm ▸ kk)
  let f(i:Fin j):=rimKey s (near i)
  have fi:Injective f:=fun i k h=>inj (rimKey_inj s (source i) (source k) h)
  let a:=Tuple.sort f
  let w:Fin j→Bool:=fun i=>col (e (a i))
  have mixed (b:Bool) (wb:∃i,col i=b) : ∃i,w i=b := by
    obtain ⟨i,hi⟩:=wb
    exact ⟨a.symm (e.symm i),by simpa only [w,Equiv.apply_symm_apply] using hi⟩
  refine ⟨⟨w,mixed true white,mixed false black⟩,⟨{
    rot:=Equiv.refl _
    cyclic:=⟨0,fun i=>by simp only [Equiv.refl_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]⟩
    V:=fun i=>{q | z+q ∈ W.region (e (a i)) ∩ {v|s≤latticeDist z v}}
    x:=fun i=>near (a i)
    y:=fun i=>-z+W.target (e (a i))
    separate:=?_
    inner:=fun i=>source (a i)
    outer:=fun i=>(eq _).trans (W.ends _)
    order:=(Tuple.monotone_sort f).strictMono_of_injective (fi.comp a.injective)
    subset:=?_
    walk:=?_ }⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun _ h h'=> Set.disjoint_left.mp (W.disjoint (e.injective.ne (a.injective.ne ne))) h.1 h'.1
  · intro i q hq
    have ht:=W.colored (e (a i)) hq.1
    have rad:latticeDist z (z+q)=siteRadius q := by simp [latticeDist]
    exact ⟨rad ▸ hq.2,rad ▸ (show latticeDist z (z+q)≤t from ht.2),color _ _ ht.1⟩
  · intro i
    apply (path (a i)).add_left (-z)
    intro q hq
    change z+(-z+q) ∈ W.region (e (a i)) ∩ {v|s≤latticeDist z v}
    simpa only [add_neg_cancel_left] using hq

theorem critical_word_subset {D:ℝ→Set Site} {B:ℝ} (disks:PhysicalArm.DiskMasks D B)
    {j s t:ℕ} (w:MixedWord j) (hs:1≤s)
    (wide:2*(padding B)^2*(s:ℝ)≤(t:ℝ)) :
    event w s t ⊆ PhysicalArm.event D j (padding B*(s:ℝ)) ((t:ℝ)/padding B) := by
  rintro ω ⟨H⟩
  let col (i:Fin j):=w.val (H.rot i)
  let C (i:Fin j):={q:Site|ω q=col i}
  let W:ColorArmBundle (Fin j) C 0 s t := {
    region:=H.V,source:=H.x,target:=H.y,disjoint:=H.separate,
    colored:=fun i q h=>⟨(H.subset i q h).2.2,by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using (H.subset i q h).2.1⟩,
    starts:=fun i=>by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using (H.inner i).le,
    ends:=fun i=>by simpa only [latticeDist,sub_zero] using H.outer i,
    walk:=H.walk}
  obtain ⟨i,wi⟩:=w.property.1
  obtain ⟨k,wk⟩:=w.property.2
  have Q:=PhysicalArm.crop_box disks (Equiv.refl _) C W col
    ⟨H.rot.symm i,by simpa only [col,Equiv.apply_symm_apply] using wi⟩
    ⟨H.rot.symm k,by simpa only [col,Equiv.apply_symm_apply] using wk⟩
    (fun _ _ h=>h) hs wide
  have same:shiftConfig (0:Site) ω=ω:=by funext x; simp only [shiftConfig,zero_add]
  rwa [same] at Q

#print axioms rimKey_inj
#print axioms word_of_bundle
#print axioms critical_word_subset
end KiwiLean.R404.Triangular.Nolin

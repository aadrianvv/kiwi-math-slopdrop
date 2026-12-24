import KiwiLean.R404.Dec23NolinRhombusWords

/-! Nolin §4.1 allows both extremities to be uncolored. We record
counterclockwise order where the actual first edges meet the half-integer
rhombus, so even coincident boundary vertices are not conflated. The
subsequent DGLZ comparison uses only the strict interior of the annulus. -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip

private theorem coordinate_step {ax ay bx by':ℤ} (e:adjacent (ax,ay) (bx,by')) :
    (bx=ax+1 ∧ by'=ay) ∨ (bx=ax-1 ∧ by'=ay) ∨
    (bx=ax ∧ by'=ay+1) ∨ (bx=ax ∧ by'=ay-1) ∨
    (bx=ax+1 ∧ by'=ay-1) ∨ (bx=ax-1 ∧ by'=ay+1) := by
  have one {v:ℤ} (h:|v|=1):v=1 ∨ v= -1 := abs_eq_abs.mp (h.trans (by decide : (1:ℤ)=|1|))
  change (|bx-ax|=1 ∧ by'=ay) ∨ (bx=ax ∧ |by'-ay|=1) ∨ (bx+by'=ax+ay ∧ |bx-ax|=1) at e
  rcases e with ⟨h,h'⟩|⟨h',h⟩|⟨h',h⟩
  all_goals rcases one h with hh|hh <;> omega

theorem midpoint_layer {a b:Site} {s:ℕ} (ha:siteRadius a=s) (hb:siteRadius b=s+1)
    (edge:adjacent a b) : siteRadius (a+b)=2*s+1 := by
  rcases a with ⟨ax,ay⟩; rcases b with ⟨bx,by'⟩
  change max ax.natAbs ay.natAbs=s at ha
  change max bx.natAbs by'.natAbs=s+1 at hb
  change max (ax+bx).natAbs (ay+by').natAbs=2*s+1
  have step:=coordinate_step edge
  have A: -(s:ℤ)≤ax ∧ ax≤s ∧ -(s:ℤ)≤ay ∧ ay≤s := by omega
  have F:bx= -(s:ℤ)-1 ∨ bx=(s:ℤ)+1 ∨ by'= -(s:ℤ)-1 ∨ by'=(s:ℤ)+1 := by omega
  omega

/-- Two embedded lattice edges do not have a common midpoint unless
they are the same edge up to reversal. The parity constraints are exact. -/
theorem midpoint_determines_edge {a b c d:Site} (ab:adjacent a b) (cd:adjacent c d)
    (h:a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases a with ⟨ax,ay⟩;rcases b with ⟨bx,by'⟩;rcases c with ⟨cx,cy⟩;rcases d with ⟨dx,dy⟩
  have p := congrArg Prod.fst h
  have q := congrArg Prod.snd h
  change ax+bx=cx+dx at p
  change ay+by'=cy+dy at q
  simp only [Prod.mk.injEq]
  have st:=coordinate_step ab
  have st':=coordinate_step cd
  omega

structure RelaxedWitness {j:ℕ} (w:MixedWord j) (s t:ℕ) (ω:Config) where
  rot : Equiv.Perm (Fin j)
  cyclic : ∃k:ℕ,∀i:Fin j,(rot i).val=(i.val+k)%j
  a : Fin j→Site
  x : Fin j→Site
  y : Fin j→Site
  b : Fin j→Site
  first : ∀i,siteRadius (a i)=s ∧ adjacent (a i) (x i) ∧ siteRadius (x i)=s+1
  last : ∀i,siteRadius (b i)=t ∧ adjacent (y i) (b i) ∧ siteRadius (y i)+1=t
  order : StrictMono (fun i=>rimKey (2*s+1) (a i+x i))
  path : ∀i,latticeWalkGraph.Walk (x i) (y i)
  simple : ∀i,(path i).IsPath
  disjoint : Pairwise (Disjoint on fun i=>{q:Site|q∈(path i).support})
  colored : ∀i,∀q∈(path i).support,s<siteRadius q ∧ siteRadius q<t ∧ ω q=w.val (rot i)

def relaxedEvent {j:ℕ} (w:MixedWord j) (s t:ℕ) : Set Config := {ω|Nonempty (RelaxedWitness w s t ω)}

theorem relaxed_measurable {j:ℕ} (w:MixedWord j) (s t:ℕ) : MeasurableSet (relaxedEvent w s t) := by
  apply ReadsColors.measurableSet (S:=boxAround 0 t) _ (finite_boxAround 0 t)
  intro ω ν eq
  have changeColors {ω ν:Config} (same:EqOn ω ν (boxAround 0 t)) (H:ω∈relaxedEvent w s t) : ν∈relaxedEvent w s t := by
    obtain ⟨a⟩:=H
    refine ⟨{ a with colored := ?_ }⟩
    intro i q hq
    obtain ⟨ha,hb,hc⟩:=a.colored i q hq
    have mem:q∈boxAround 0 t := by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using hb.le
    exact ⟨ha,hb,(same mem).symm.trans hc⟩
  exact ⟨changeColors eq,changeColors eq.symm⟩

theorem relaxed_of_bundle {j:ℕ} {ι:Type*} (e:Fin j≃ι) {ω:Config} {z:Site} {s t:ℕ}
    (lt:s+1<t) (C:ι→Set Site) (W:ColorArmBundle ι C z s t)
    (col:ι→Bool) (white:∃i,col i=true) (black:∃i,col i=false)
    (color:∀i,∀v∈C i, ω v=col i) :
    ∃w:MixedWord j, shiftConfig z ω ∈ relaxedEvent w s t := by
  let I:={q:Site|siteRadius q≤s}
  let O:={q:Site|siteRadius q<t}
  let V (i:Fin j):={q:Site|z+q∈W.region (e i)}
  have eq(v:Site):siteRadius (-z+v)=latticeDist z v := by simp only [latticeDist,sub_eq_add_neg,add_comm (-z) v]
  have clip (i:Fin j):Crosses (G:=latticeWalkGraph) I O (V i) := by
    apply crop (a:=-z+W.source (e i)) (b:=-z+W.target (e i))
    · exact (eq _).trans_le (W.starts _)
    · change ¬siteRadius (-z+W.target (e i))<t
      rw [eq,W.ends];omega
    · exact fun _ h=>(show siteRadius _≤s from h).trans_lt (by omega)
    · intro a ha b edge
      change siteRadius b<t
      have := adjacent_siteRadius_le edge
      change siteRadius a≤s at ha
      omega
    · apply (W.walk (e i)).add_left (-z)
      intro q hq
      change z+(-z+q) ∈ W.region (e i)
      simpa only [add_neg_cancel_left] using hq
  choose x y inn out P simpP good using clip
  choose a aI ax using inn
  choose b bO yb using out
  have boundaries (i:Fin j) :
      (siteRadius (a i)=s ∧ adjacent (a i) (x i) ∧ siteRadius (x i)=s+1) ∧
      siteRadius (b i)=t ∧ adjacent (y i) (b i) ∧ siteRadius (y i)+1=t := by
    have hi:=good i (x i) (P i).start_mem_support
    have ho:=good i (y i) (P i).end_mem_support
    have al:siteRadius (a i)≤s := aI i
    have ol:¬siteRadius (b i)<t := bO i
    have xl:¬siteRadius (x i)≤s := hi.2.2
    have yl:siteRadius (y i)<t := ho.2.1
    have ei:=adjacent_siteRadius_le (ax i)
    have eo:=adjacent_siteRadius_le (yb i)
    exact ⟨⟨by omega,ax i,by omega⟩,by omega,yb i,by omega⟩
  let key(i:Fin j):=rimKey (2*s+1) (a i+x i)
  have mm(i:Fin j):siteRadius (a i+x i)=2*s+1 :=
    midpoint_layer (boundaries i).1.1 (boundaries i).1.2.2 (ax i)
  have ki : Injective key := by
    intro i k same
    have mids := rimKey_inj (2*s+1) (mm i) (mm k) same
    rcases midpoint_determines_edge (ax i) (ax k) mids with ⟨_,xx⟩|⟨bad,_⟩
    · by_contra ne
      have iS := (good i (x i) (P i).start_mem_support).1
      have kS := (good k (x k) (P k).start_mem_support).1
      exact Set.disjoint_left.mp (W.disjoint (e.injective.ne ne)) iS (xx.symm ▸ kS)
    · have h:siteRadius (a i)=siteRadius (x k):=congrArg siteRadius bad
      rw [(boundaries i).1.1,(boundaries k).1.2.2] at h;omega
  let orderPerm:=Tuple.sort key
  let w:Fin j→Bool:=fun i=>col (e (orderPerm i))
  have mixed (v:Bool) (h:∃i,col i=v):∃i,w i=v := by
    obtain ⟨i,hi⟩:=h
    exact ⟨orderPerm.symm (e.symm i),by simpa only [w,Equiv.apply_symm_apply] using hi⟩
  refine ⟨⟨w,mixed true white,mixed false black⟩,⟨{
    rot:=Equiv.refl _
    cyclic:=⟨0,fun i=>by simp only [Equiv.refl_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]⟩
    a:=a ∘ orderPerm, x:=x ∘ orderPerm,y:=y ∘ orderPerm,b:=b ∘ orderPerm
    first:=fun i=>(boundaries (orderPerm i)).1
    last:=fun i=>(boundaries (orderPerm i)).2
    order:=(Tuple.monotone_sort key).strictMono_of_injective (ki.comp orderPerm.injective)
    path:=fun i=>P (orderPerm i)
    simple:=fun i=>simpP (orderPerm i)
    disjoint:=?_,colored:=?_
    }⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun q hi hk => Set.disjoint_left.mp
      (W.disjoint (e.injective.ne (orderPerm.injective.ne ne))) (good _ q hi).1 (good _ q hk).1
  · intro i q hq
    have g:=good (orderPerm i) q hq
    exact ⟨lt_of_not_ge g.2.2,g.2.1,color _ _ (W.colored _ g.1).1⟩

private theorem walk_in_support {u v:Site} (p:latticeWalkGraph.Walk u v) :
    Walk {x:Site|x∈p.support} u v := by
  induction p with
  | nil => exact Walk.refl (by simp)
  | @cons a b c edge q ih =>
    have p₁:Walk {x:Site|x∈(SimpleGraph.Walk.cons edge q).support} a b :=
      (Walk.refl (by simp)).tail edge (by simp [q.start_mem_support])
    exact p₁.trans (ih.mono (by intro x h; exact List.mem_cons_of_mem _ h))

/-- Cropping at the *critical* parameter discards both uncolored
extremities. No assertion concerning their colors is required. -/
theorem relaxed_to_disk {D:ℝ→Set Site} {B:ℝ} (disks:PhysicalArm.DiskMasks D B)
    {j s t S:ℕ} (w:MixedWord j) (extend:s+1≤S)
    (wide:2*(padding B)^2*(S:ℝ)≤((t-1:ℕ):ℝ)) :
    relaxedEvent w s t ⊆ PhysicalArm.event D j (padding B*(S:ℝ)) (((t-1:ℕ):ℝ)/padding B) := by
  rintro ω ⟨H⟩
  let col (i:Fin j) : Bool :=w.val (H.rot i)
  let C (i:Fin j) : Set Site :={q:Site|ω q=col i}
  let W:ColorArmBundle (Fin j) C 0 S (t-1) := {
    region:=fun i=>{q|q∈(H.path i).support},source:=H.x,target:=H.y,disjoint:=H.disjoint,
    colored:=by
      intro i q h
      have g:=H.colored i q h
      refine ⟨g.2.2,?_⟩
      change latticeDist 0 q≤t-1
      simp only [latticeDist,sub_zero];omega
    starts:=fun i=>by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using (H.first i).2.2.trans_le extend,
    ends:=by
      intro i; simp only [latticeDist,sub_zero]; have := (H.last i).2.2;omega
    walk:=fun i=>walk_in_support _}
  obtain ⟨i,wi⟩:=w.property.1;obtain ⟨k,wk⟩:=w.property.2
  have Q:=PhysicalArm.crop_box disks (Equiv.refl _) C W col
    ⟨H.rot.symm i,by simpa only [col,Equiv.apply_symm_apply] using wi⟩
    ⟨H.rot.symm k,by simpa only [col,Equiv.apply_symm_apply] using wk⟩
    (fun _ _ h=>h) (by omega) wide
  have same:shiftConfig (0:Site) ω=ω:=by funext x;simp only [shiftConfig,zero_add]
  rwa [same] at Q

#print axioms midpoint_determines_edge
#print axioms relaxed_of_bundle
#print axioms relaxed_to_disk
end KiwiLean.R404.Triangular.Nolin

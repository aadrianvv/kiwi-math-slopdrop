import KiwiLean.R404.TriangularCylinderBK
import KiwiLean.R404.TriangularArmGluing

/-! A nearby, but different, macroscopic cluster need not be ruled out via a speculative six-arm theorem. Two distinct open components crossing an annulus give finite disjoint BK witnesses for one and the same ordinary annular open path event. The actual inner root arm reads a disjoint set of independent labels. All terms below are literal triangular Bernoulli probabilities, for either sign of p−1/2. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators

def annMask (x:Site) (s t:ℕ):Set Site:=boxAround x t∩(boxAround x (s-1))ᶜ

def annWitness (ω:Config) (x:Site) (s t:ℕ) (U:Set Site):Prop:=
  U⊆openSites ω∩annMask x s t ∧ ∃a b,latticeDist x a=s ∧ latticeDist x b=t ∧ Walk U a b

def twinOpenAnnulus (x:Site)(s t:ℕ):Set Config:=
  {ω|∃U V:Set Site,Disjoint U V ∧ annWitness ω x s t U ∧ annWitness ω x s t V}

theorem twin_annulus_reads (x:Site)(s t:ℕ):ReadsSites (annMask x s t) (twinOpenAnnulus x s t):=by
  intro ω ν agree
  have move {a b:Config} (same:∀z∈annMask x s t,a z=b z):
      a∈twinOpenAnnulus x s t→b∈twinOpenAnnulus x s t:=by
    rintro ⟨U,V,dis,u,v⟩
    have swap {W:Set Site} (w:annWitness a x s t W):annWitness b x s t W:=by
      refine ⟨?_,w.2⟩
      intro z hz
      have h:=w.1 hz
      exact ⟨(same z h.2).symm.trans h.1,h.2⟩
    exact ⟨U,V,dis,swap u,swap v⟩
  exact ⟨move agree,move (fun z hz=>(agree z hz).symm)⟩

theorem twin_annulus_bk (p:Icc (0:ℝ) 1) (x:Site)(s t:ℕ):
    (siteLaw p).real (twinOpenAnnulus x s t)≤((siteLaw p).real {ω|OpenAnnulus ω x s t})^2:=by
  let E:Set Config:={ω|OpenAnnulus ω x s t}
  have inc:IncreasingColors E:=by
    rintro ω ν ⟨a,b,aa,bb,w⟩ chg
    exact ⟨a,b,aa,bb,w.mono (V:=openSites ω∩annMask x s t) (fun z hz=>⟨chg z hz.1,hz.2⟩)⟩
  have force {ω:Config} {U:Set Site} (arm:annWitness ω x s t U):ColorForces U ω E:=by
    intro ν eq
    obtain ⟨a,b,aa,bb,w⟩:=arm.2
    exact ⟨a,b,aa,bb,w.mono (V:=openSites ν∩annMask x s t) (fun z hz=>⟨(eq hz).trans (arm.1 hz).1,(arm.1 hz).2⟩)⟩
  have sub:twinOpenAnnulus x s t⊆repeatedColorOccurrence E 2:=by
    rintro ω ⟨U,V,dis,u,v⟩
    refine ⟨![U,V],?_,?_⟩
    · intro i j ne
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact dis
      · exact dis.symm
      · exact (ne rfl).elim
    · intro i
      fin_cases i
      · exact force u
      · exact force v
  exact (measureReal_mono sub (measure_ne_top _ _)).trans
    (siteLaw_BK_repeated p ((finite_boxAround x t).subset inter_subset_left) (reads_openAnnulus x s t).asColors inc 2)

theorem inner_arm_times_two_outer (p:Icc (0:ℝ) 1) (x:Site) (s t:ℕ):
    (siteLaw p).real (fullPlaneArm x (s-1)∩twinOpenAnnulus x s t)≤
      (siteLaw p).real (fullPlaneArm x (s-1))*((siteLaw p).real {ω|OpenAnnulus ω x s t})^2:=by
  have dis:Disjoint (boxAround x (s-1)) (annMask x s t):=Set.disjoint_left.mpr fun _ h h' => h'.2 h
  rw [measureReal_inter_of_reads p (finite_boxAround x _) ((finite_boxAround x t).subset inter_subset_left)
     dis (reads_fullPlaneArm x _) (twin_annulus_reads x s t)]
  exact mul_le_mul_of_nonneg_left (twin_annulus_bk p x s t) measureReal_nonneg

private theorem component_annular_witness {ω:Config} {s t:ℕ} (sp:0<s) (st:s≤t)
    {U:Set Site} (op:U⊆openSites ω) {x a b:Site} (w:Walk U a b)
    (inner:a∈boxAround x (s-1)) (outer:b∉boxAround x t):
    ∃A:Set Site,A⊆U ∧ annWitness ω x s t A:=by
  have wide:a∈boxAround x t:=(show latticeDist x a≤s-1 from inner).trans (by omega)
  obtain ⟨y,yy,P⟩:=walk_first_hit_radius_prefix w wide outer
  have off:y∉boxAround x (s-1):=fun h=>(show ¬latticeDist x y≤s-1 by omega) h
  obtain ⟨z,zz,Q⟩:=after_last_inner sp P inner off
  let A:=(U∩boxAround x t)∩(boxAround x (s-1))ᶜ
  exact ⟨A,fun _ h=>h.1.1,fun _ h=>⟨op h.1.1,h.1.2,h.2⟩,z,y,zz,yy,Q⟩

/-- Two distinct pieces can lie in any chosen board, even a random board. If one passes through x and the other through a nearby y and both reach the outer box, the true label configuration pays a local arm and the disjoint annular pair. -/
theorem false_component_pays_twice {ω:Config} {U:Set Site} (op:U⊆openSites ω) {x y a b:Site}
    {s t:ℕ}(sp:0<s)(st:s≤t)(near:y∈boxAround x (s-1))
    (p:Walk U x a) (q:Walk U y b) (A:a∉boxAround x t) (B:b∉boxAround x t)
    (different:¬Walk U x y):ω∈fullPlaneArm x (s-1)∩twinOpenAnnulus x s t:=by
  let C:Set Site:={z|Walk U x z}
  let D:Set Site:={z|Walk U y z}
  have Cw:Walk C x a:=by
    have aux {a:Site} (w:Walk U x a):Walk C x a:=by
      rcases w with ⟨hx,w⟩
      induction w with
      | refl=>exact Walk.refl (Walk.refl hx)
      | tail w e ih=>exact ih.tail e.1 ⟨hx,w.tail e⟩
    exact aux p
  have Dw:Walk D y b:=by
    have aux {b:Site} (w:Walk U y b):Walk D y b:=by
      rcases w with ⟨hy,w⟩
      induction w with
      | refl=>exact Walk.refl (Walk.refl hy)
      | tail w e ih=>exact ih.tail e.1 ⟨hy,w.tail e⟩
    exact aux q
  have dis:Disjoint C D:=Set.disjoint_left.mpr (fun z u v=>different (u.trans v.symm))
  have x0:x∈boxAround x (s-1):=by simp [boxAround,latticeDist_self]
  obtain ⟨I,ic,ii⟩:=component_annular_witness sp st (fun z hz=>op ((show Walk U x z from hz).target_mem)) Cw x0 A
  obtain ⟨J,jd,jj⟩:=component_annular_witness sp st (fun z hz=>op ((show Walk U y z from hz).target_mem)) Dw near B
  have ax:t<latticeDist x a:=lt_of_not_ge A
  exact ⟨⟨a,by omega,p.mono op⟩,I,J,dis.mono ic jd,ii,jj⟩

#print axioms twin_annulus_bk
#print axioms inner_arm_times_two_outer
#print axioms false_component_pays_twice
end KiwiLean.R404.Triangular.RecordCross
end


import KiwiLean.R404.Dec23AnimalCentral

/-! Exact stopped exploration on an arbitrary finite piece of the triangular
lattice, from any set of start sites. A leaf consists of every reached
occupied site, the tested vacant starts, and the vacant neighboring
sites inside the board. Untested colors are genuinely integrated out. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators

def reached (B A:Finset Site)(ω:Config):Finset Site:=
  B.filter (fun y=>∃x∈A,Walk (openSites ω ∩ (B:Set Site)) x y)

theorem mem_reached {B A:Finset Site}{ω:Config}{y:Site}:y∈reached B A ω ↔
    ∃x∈A,Walk (openSites ω ∩ (B:Set Site)) x y:=by
  constructor
  · intro h;exact (Finset.mem_filter.mp h).2
  · rintro ⟨x,hx,w⟩
    exact Finset.mem_filter.mpr ⟨w.target_mem.2,x,hx,w⟩

theorem reached_sub_board (B A:Finset Site)(ω:Config):reached B A ω⊆B:=Finset.filter_subset _ _

def vacancy (B A C:Finset Site):Finset Site:=((A∩B)\C) ∪ ((animalBoundary C)∩B)

theorem vacancy_out {B A C:Finset Site}{y:Site}(h:y∈vacancy B A C):y∉C:=by
  rcases Finset.mem_union.mp h with left|right
  · exact (Finset.mem_sdiff.mp left).2
  · exact (mem_animalBoundary.mp (Finset.mem_inter.mp right).1).2

theorem vacant_bits {B A:Finset Site}{ω:Config}{y:Site}
    (h:y∈vacancy B A (reached B A ω)):ω y=false:=by
  have out:=vacancy_out h
  cases b:ω y with
  | false=>rfl
  | true=>
    exfalso;apply out;apply mem_reached.mpr
    rcases Finset.mem_union.mp h with fromStart|fromEdge
    · obtain ⟨inA,inB⟩:=Finset.mem_inter.mp (Finset.mem_sdiff.mp fromStart).1
      exact ⟨y,inA,Walk.refl ⟨b,inB⟩⟩
    · obtain ⟨bd,inB⟩:=Finset.mem_inter.mp fromEdge
      obtain ⟨⟨x,hx,xy⟩,_⟩:=mem_animalBoundary.mp bd
      obtain ⟨r,ra,path⟩:=mem_reached.mp hx
      exact ⟨r,ra,path.tail xy ⟨b,inB⟩⟩

def Leaf (B A:Finset Site):= ↥(Set.range (reached B A))
instance (B A:Finset Site):Finite (Leaf B A):=by
  apply Finite.of_injective (fun a:Leaf B A => (⟨a.val,Finset.mem_powerset.mpr (by
    obtain ⟨ω,h⟩:=a.property;rw [←h];exact reached_sub_board B A ω)⟩:↥B.powerset))
  intro a b h;exact Subtype.ext (congrArg (fun x:↥B.powerset=>x.val) h)
noncomputable instance (B A:Finset Site):Fintype (Leaf B A):=Fintype.ofFinite _

def atom {B A:Finset Site}(a:Leaf B A):Set Config:={ω|reached B A ω=a.val}

def cylinder (C D:Finset Site):Set Config:=
  ((C∪D:Finset Site):Set Site).pi (fun x=>({decide (x∈C)}:Set Bool))

theorem atom_eq_cylinder {B A:Finset Site}(a:Leaf B A):
    atom a=cylinder a.val (vacancy B A a.val):=by
  obtain ⟨ω₀,orig⟩:=a.property
  let C:=a.val
  have C₀:reached B A ω₀=C:=orig
  ext ω
  constructor
  · intro h x test
    change reached B A ω=C at h
    change ω x=decide (x∈C)
    by_cases yes:x∈C
    · have r:x∈reached B A ω:=h ▸ yes
      obtain ⟨y,_,w⟩:=mem_reached.mp r
      simpa only [decide_eq_true yes] using (show ω x=true from w.target_mem.1)
    · have q:x∈vacancy B A C:=(Finset.mem_union.mp test).resolve_left yes
      rw [←h] at q
      simpa only [decide_eq_false yes] using vacant_bits q
  · intro bits
    have occ (x:Site)(hx:x∈C):ω x=true:=by
      have hh:ω x=decide (x∈C):=bits x (Finset.mem_union_left (vacancy B A C) hx)
      simpa only [decide_eq_true hx] using hh
    have vac (x:Site)(hx:x∈vacancy B A C):ω x=false:=by
      have hh:ω x=decide (x∈C):=bits x (Finset.mem_union_right C hx)
      simpa only [decide_eq_false (vacancy_out hx)] using hh
    change reached B A ω=C
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨r,ra,w⟩:=mem_reached.mp hz
      have rC:r∈C:=by
        by_contra outside
        have shut:=vac r (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨ra,w.1.2⟩,outside⟩))
        have red:ω r=true:=w.1.1
        simp [shut] at red
      rcases w.stay_or_first_exit (show r∈(C:Set Site) from rC) with stay|⟨x,y,v,xy,yOpen,yOut⟩
      · exact stay.target_mem.2
      · have shut:=vac y (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mem_animalBoundary.mpr ⟨⟨x,v.target_mem.2,xy⟩,yOut⟩,yOpen.2⟩))
        have red:ω y=true:=yOpen.1
        simp [shut] at red
    · intro z hz
      obtain ⟨r,ra,w⟩:=mem_reached.mp (show z∈reached B A ω₀ from C₀ ▸ hz)
      have good:=w.restrict_of_component (V:=(C:Set Site)) (fun _ v => C₀ ▸ mem_reached.mpr ⟨r,ra,v⟩)
      exact mem_reached.mpr ⟨r,ra,good.mono (V:=openSites ω∩(B:Set Site)) (fun x hx=>⟨occ x hx.2,hx.1.2⟩)⟩

theorem measurable_atom {B A:Finset Site}(a:Leaf B A):MeasurableSet (atom a):=by
  rw [atom_eq_cylinder];exact MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _=>measurableSet_singleton _)

theorem cylinder_probability {C D:Finset Site}(d:Disjoint C D)(p:Icc (0:ℝ) 1):
    (siteLaw p).real (cylinder C D)=(p:ℝ)^C.card*(1-(p:ℝ))^D.card:=by
  rw [cylinder,measureReal_def,siteLaw,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _),ENNReal.toReal_prod]
  have yes:(bernoulliMeasure true false p {true}).toReal=(p:ℝ):=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (mem_singleton true) (by simp)
  have no:(bernoulliMeasure true false p {false}).toReal=1-(p:ℝ):=by
    change (bernoulliMeasure true false p).real {false}=1-(p:ℝ)
    rw [bernoulliMeasure_real_apply p (measurableSet_singleton false)];simp [unitInterval.symm]
  rw [Finset.prod_union d]
  congr 1
  · rw [←Finset.prod_const];apply Finset.prod_congr rfl;intro x hx
    simp only [decide_eq_true hx,yes]
  · rw [←Finset.prod_const];apply Finset.prod_congr rfl;intro x hx
    simp only [decide_eq_false (fun h=>Finset.disjoint_left.mp d h hx),no]

theorem atom_probability {B A:Finset Site}(a:Leaf B A)(p:Icc (0:ℝ) 1):
    (siteLaw p).real (atom a)=(p:ℝ)^a.val.card*(1-(p:ℝ))^(vacancy B A a.val).card:=by
  rw [atom_eq_cylinder];exact cylinder_probability (Finset.disjoint_left.mpr (fun _ hc hd=>vacancy_out hd hc)) p

#print axioms atom_eq_cylinder
#print axioms atom_probability
end KiwiLean.R404.Triangular.BoardExposure
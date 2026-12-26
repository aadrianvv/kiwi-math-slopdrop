import KiwiLean.R404.Dec26OrdinaryFreshBranchProduct

/-! No conditioning on one preselected pocket geometry. The actual
single-field exploration picks the complete exterior and hence the
observer chambers and their internal tests. Over ANY allowed collection
of exterior geometries, the joint price is the mixture of the same
geometry weights and *independent unconditioned* child prices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.FreshForest
open Set MeasureTheory Function KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped ENNReal Classical BigOperators

def exteriors (V W:Set Site)(fin:V.Finite):Finset (Set Site) :=
  fin.powerset.toFinset.image (fun h=>h ∪ W)

theorem true_exterior_mem (V W:Set Site)(fin:V.Finite)(w:Config):
    future V W w∈exteriors V W fin := by
  apply Finset.mem_image.mpr
  refine ⟨future V W w ∩ V,fin.powerset.mem_toFinset.mpr inter_subset_right,?_⟩
  ext z
  constructor
  · intro h
    rcases h with mem|hw
    · exact mem.1
    · exact frontier_subset V W w hw
  · intro hz
    by_cases v:z∈V
    · exact Or.inl ⟨hz,v⟩
    · obtain ⟨_,_,path⟩:=hz
      exact Or.inr (path.target_mem.resolve_left (fun o=>v o.2))

theorem branching_price {I:Type*} [Fintype I] (p:Icc (0:ℝ) 1)(V W:Set Site)(fin:V.Finite)
    (keep:Set (Set Site))(screen:(Set Site)→(Set Site → Set Site)→Prop)
    (x:Set Site→I→Site)(sep:∀F∈keep,∀i j,i≠j→¬Walk (unseen V F) (x F i) (x F j))
    (E:Set Site→I→Set Config)(read:∀F i,ReadsColors (pocket V F (x F i)) (E F i)):
    let active:=(exteriors V W fin).filter (·∈keep)
    (siteLaw p).real {w|let F:=future V W w
      F∈keep ∧ screen F (fun A=>future V (A∩W) w) ∧ ∀i,w∈E F i} =
      ∑ F∈active,(siteLaw p).real (outsideCell V W F (screen F)) * ∏i,(siteLaw p).real (E F i) := by
  intro active
  let T:=fun F=>outsideCell V W F (screen F) ∩ ⋂i,E F i
  have eq : {w|let F:=future V W w; F∈keep ∧ screen F (fun A=>future V (A∩W) w) ∧
      ∀i,w∈E F i} = ⋃ F∈active,T F := by
    ext w
    constructor
    · rintro ⟨ok,s,h⟩
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨true_exterior_mem _ _ _ _,ok⟩,⟨rfl,s⟩,mem_iInter.mpr h⟩
    · rintro wh
      obtain ⟨F,mem,⟨hF,s⟩,hE⟩:=mem_iUnion₂.mp wh
      change future V W w∈keep ∧ screen (future V W w) (fun A=>future V (A∩W) w) ∧ ∀i,w∈E (future V W w) i
      rw [hF]
      exact ⟨(Finset.mem_filter.mp mem).2,s,mem_iInter.mp hE⟩
  have dis:PairwiseDisjoint (active:Set (Set Site)) T := by
    intro F _ H _ ne
    exact Set.disjoint_left.mpr fun _ w v=>ne (w.1.1.symm.trans v.1.1)
  have measure(F):MeasurableSet (T F) :=
    ((cell_reads V W F _).measurableSet (fin.subset sdiff_subset)).inter
      (MeasurableSet.iInter fun i=>(read F i).measurableSet
        (fin.subset (fun _ m=>(pocket_subset V F (x F i) m).1)))
  rw [eq,measureReal_biUnion_finset dis (fun F _=>measure F)]
  exact Finset.sum_congr rfl fun F h=>fresh_branch_product p V W F fin (screen F)
    (x F) (sep F (Finset.mem_filter.mp h).2) (E F) (read F)

#print axioms branching_price
end KiwiLean.R404.Triangular.GPSPlane.FreshForest
end


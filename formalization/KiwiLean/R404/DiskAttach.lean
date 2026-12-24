import KiwiLean.R404.DiskRadial
import KiwiLean.R404.DiskWires

/-! # Attaching noncorner annular contacts to the central star -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open Nolin.Gates
open scoped Classical
open Switch.Square

variable {R : ℝ} {w : Config} {s : ℕ}

private theorem close (i j : Fin 4) (diff : i.val % 2 ≠ j.val % 2)
    (near : ¬opposite (i.castLE fourSix) (j.castLE fourSix)) :
    adjacent (entry fourSix i) (entry fourSix j) := by
  revert diff near
  fin_cases i <;> fin_cases j <;> unfold opposite adjacent <;> decide

private theorem color_path (W : Fin 4 → Set Site) (off : Pairwise fun i j => Disjoint (W i) (W j))
    (b : Bool) : ∃ v : Config, ∀ i z, z ∈ W i → v z = parityColor b i := by
  refine ⟨fun z => decide (∃ i, z ∈ W i ∧ parityColor b i = true),?_⟩
  intro i z hz
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨i,hz,h⟩⟩
  rintro ⟨j,hj,h⟩
  have eq : i = j := by_contra fun ne => Set.disjoint_left.mp (off ne) hz hj
  exact eq.symm ▸ h

theorem Routes.fill (A : Routes R s w) (near : 2*((s:ℝ)+2) < R)
    (margin : ∀ i, min (A.start i).1.natAbs (A.start i).2.natAbs + 100 < s+1) :
    w ∈ annulus R s := by
  have root : (0:Site) ∈ boxAround 0 s := by simp [boxAround,latticeDist,siteRadius]
  have inj : Function.Injective A.start := by
    intro i j h
    exact by_contra fun ne => Set.disjoint_left.mp (A.off ne) (A.path i).1 (h.symm ▸ (A.path j).1)
  obtain ⟨σ,V,a,dis,sub,path,edge⟩ := pins A.start inj A.rim margin
  let W i := V i ∪ A.trace (σ i)
  have no (i j) : Disjoint (V i) (A.trace j) :=
    Set.disjoint_left.mpr fun _ l r => (A.sub j r).2 (sub i l).1
  have off : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j ne
    simp only [W,disjoint_union_left,disjoint_union_right]
    exact ⟨⟨dis ne,(no _ _).symm⟩,no _ _,A.off (σ.injective.ne ne)⟩
  have interior (i) : W i ⊆ inside R \ {0} := by
    rintro z (h|h)
    · exact ⟨contained near (sub i h).1,(sub i h).2⟩
    exact ⟨(A.sub _ h).1,fun e => (A.sub _ h).2 ((mem_singleton_iff.mp e).symm ▸ root)⟩
  let dir := Fin.castLE fourSix
  have road (i) : Walk (W i) (neighbor (dir i)) ((A.last ∘ σ) i) :=
    (((path i).mono subset_union_left).tail (edge i) (Or.inr (A.path _).1)).trans
      ((A.path _).mono subset_union_right)
  have short (i j : Fin 4) (diff : i.val % 2 ≠ j.val % 2) (near : ¬opposite (dir i) (dir j)) :
      Walk (W i ∪ W j) (neighbor (dir i)) (neighbor (dir j)) :=
    (Walk.refl (Or.inl (road i).1)).tail (close i j diff near) (Or.inr (road j).1)
  have sorted : StrictMono dir := fun _ _ h => h
  have alt := order (contained near root) interior off road sorted short σ.symm (by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using A.cyclic)
  obtain ⟨b,hb⟩ := inverse_parity ranked σ.symm alt A.first
  have color i : parityColor b i = parityColor A.first (σ i) := by
    simpa using hb (σ i)
  obtain ⟨u,paint⟩ := color_path W off b
  let v : Config := fun z => if z ∈ boxAround 0 s then u z else w z
  have outside i : A.exit i ∉ boxAround 0 s := fun h => (A.far i).not_gt (contained near h)
  let U i := insert (A.exit (σ i)) (W i)
  refine ⟨v,fun _ h => (ite_eq_right h).symm,⟨⟨dir,sorted,b,U,?_,?_,?_⟩⟩⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro z (e|l) (f|r)
    · exact ne (σ.injective (A.distinct (e.symm.trans f)))
    · exact (A.far _).not_gt (e ▸ (interior _ r).1)
    · exact (A.far _).not_gt (f ▸ (interior _ l).1)
    exact Set.disjoint_left.mp (off ne) l r
  · rintro i z (e|h)
    · rw [e]
      refine ⟨fun he => outside (σ i) (by rw [he];exact root),?_⟩
      rw [color]
      exact (ite_eq_right (outside _)).trans (A.lastColor _)
    refine ⟨(interior _ h).2,?_⟩
    unfold v
    split
    · exact paint _ _ h
    rename_i out
    rw [color]
    exact A.color _ _ (h.resolve_left fun l => out (sub _ l).1)
  intro i
  exact ⟨_,A.far (σ i),((road i).mono (subset_insert _ _)).tail (A.edge _) (mem_insert ..)⟩

#print axioms Routes.fill
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim

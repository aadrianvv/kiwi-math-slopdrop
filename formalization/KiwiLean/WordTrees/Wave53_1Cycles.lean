import KiwiLean.WordTrees.Wave53_1Anchors
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace KiwiLean.Wave53_1
open Function
variable {X : Type*} [DecidableEq X] [Fintype X]

/-- A directed cycle as its full vertex set, including one-point loops. -/
def IsOrbitCycle (F : X → X) (C : Finset X) : Prop :=
  C.Nonempty ∧ Set.MapsTo F (C : Set X) C ∧
    ∀ x∈C, ∀ y∈C, ∃ i : ℕ, F^[i] x=y

omit [Fintype X] [DecidableEq X] in
theorem cycle_eq_of_overlap {F : X → X} {C D : Finset X}
    (hC : IsOrbitCycle F C) (hD : IsOrbitCycle F D) {x : X} (hxC : x∈C) (hxD : x∈D) :
    C=D := by
  have step {A B : Finset X} (a : IsOrbitCycle F A) (b : IsOrbitCycle F B) (hxA : x∈A)
      (hxB : x∈B) : A⊆B := by
    intro y hy
    obtain ⟨i,rfl⟩ := a.2.2 x hxA y hy
    exact (b.2.1.iterate i) hxB
  exact Finset.Subset.antisymm (step hC hD hxC hxD) (step hD hC hxD hxC)

omit [Fintype X] [DecidableEq X] in
theorem cycle_points_periodic {F : X → X} {C : Finset X} (hC : IsOrbitCycle F C)
    {x : X} (hx : x∈C) : x∈periodicPts F := by
  have hx' : F x∈C := hC.2.1 hx
  obtain ⟨i,hi⟩ := hC.2.2 _ hx' _ hx
  exact ⟨i+1,by omega,by simpa only [IsPeriodicPt,IsFixedPt,iterate_succ_apply] using hi⟩

noncomputable def cycleVertices (F : X → X) (x : X) : Finset X :=
  (Set.toFinite {y | ∃ n : ℕ, F^[n] x=y}).toFinset

omit [DecidableEq X] in
@[simp] theorem mem_cycleVertices {F : X → X} {x y : X} :
    y∈cycleVertices F x ↔ ∃ n : ℕ, F^[n] x=y := by
  simp [cycleVertices]

omit [DecidableEq X] in
theorem periodic_cycleVertices {F : X → X} {x : X} (hx : x∈periodicPts F) :
    IsOrbitCycle F (cycleVertices F x) := by
  obtain ⟨d,hd,hfix⟩ := hx
  have hfix' : F^[d] x=x := hfix.eq
  refine ⟨⟨x,mem_cycleVertices.mpr ⟨0,rfl⟩⟩,?_,?_⟩
  · intro a ha
    obtain ⟨m,rfl⟩ := mem_cycleVertices.mp ha
    exact mem_cycleVertices.mpr ⟨m+1,(iterate_succ_apply' F m x)⟩
  · intro a ha b hb
    obtain ⟨i,rfl⟩ := mem_cycleVertices.mp ha
    obtain ⟨j,rfl⟩ := mem_cycleVertices.mp hb
    have hP : F^[d*(i+1)] x=x := (hfix.mul_const (i+1)).eq
    have hle : i≤d*(i+1)+j := by nlinarith
    refine ⟨d*(i+1)+j-i,?_⟩
    rw [←iterate_add_apply, Nat.sub_add_cancel hle,add_comm (d*(i+1)) j,iterate_add_apply,hP]

omit [DecidableEq X] in
theorem periodic_iff_exists_cycle {F : X → X} {x : X} :
    x∈periodicPts F ↔ ∃ C : Finset X, IsOrbitCycle F C ∧ x∈C := by
  constructor
  · intro h
    exact ⟨_,periodic_cycleVertices h,mem_cycleVertices.mpr ⟨0,rfl⟩⟩
  · rintro ⟨C,hC,h⟩
    exact cycle_points_periodic hC h

noncomputable def cycles (F : X → X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter (IsOrbitCycle F)

omit [DecidableEq X] in
@[simp] theorem mem_cycles {F : X → X} {C : Finset X} : C∈cycles F ↔ IsOrbitCycle F C := by
  classical
  simp [cycles]

omit [DecidableEq X] in
theorem cycle_family_disjoint (F : X → X) :
    ∀ C∈cycles F, ∀ D∈cycles F, C≠D → Disjoint C D := by
  intro C hc D hd hne
  exact Finset.disjoint_left.mpr (fun x hx hx' =>
    hne (cycle_eq_of_overlap (mem_cycles.mp hc) (mem_cycles.mp hd) hx hx'))

/-- A set of vertices is a union of selected directed cycles precisely when
the function permutes that set. -/
theorem cycle_union_iff_bijOn (F : X → X) (S : Finset X) :
    (∃ C⊆cycles F, C.biUnion id=S) ↔ Set.BijOn F (S : Set X) S := by
  constructor
  · rintro ⟨C,hC,rfl⟩
    have hper : (↑(C.biUnion id) : Set X) ⊆ periodicPts F := by
      intro x hx
      obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp hx
      exact cycle_points_periodic (mem_cycles.mp (hC hD)) hxD
    refine ⟨?_,(bijOn_periodicPts F).2.1.mono hper,?_⟩
    · intro x hx
      obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨D,hD,(mem_cycles.mp (hC hD)).2.1 hxD⟩
    · intro x hx
      obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp hx
      have hD' := mem_cycles.mp (hC hD)
      obtain ⟨d,hd,hp⟩ := cycle_points_periodic hD' hxD
      have hle : (d-1).succ=d := by omega
      refine ⟨F^[d-1] x,Finset.mem_biUnion.mpr ⟨D,hD,hD'.2.1.iterate _ hxD⟩,?_⟩
      rw [←iterate_succ_apply' F (d-1) x,hle]
      exact hp.eq
  · intro hS
    let g : S → S := fun x => ⟨F x.val,hS.1 x.property⟩
    have hg : Injective g := fun a b e => Subtype.ext (hS.2.1 a.property b.property (congrArg Subtype.val e))
    let C := (cycles F).filter fun D => D⊆S
    refine ⟨C,Finset.filter_subset _ _,?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨D,hD,hyD⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp hD).2 hyD
    · intro hy
      let q : S := ⟨y,hy⟩
      have hSemi : Semiconj (Subtype.val : S → X) g F := fun _ => rfl
      have hp : y∈periodicPts F := hSemi.mapsTo_periodicPts (hg.mem_periodicPts q)
      refine Finset.mem_biUnion.mpr ⟨cycleVertices F y,Finset.mem_filter.mpr ⟨?_,?_⟩,
        mem_cycleVertices.mpr ⟨0,rfl⟩⟩
      · exact mem_cycles.mpr (periodic_cycleVertices hp)
      · intro z hz
        obtain ⟨n,rfl⟩ := mem_cycleVertices.mp hz
        exact hS.1.iterate n hy

#print axioms cycle_union_iff_bijOn
end KiwiLean.Wave53_1

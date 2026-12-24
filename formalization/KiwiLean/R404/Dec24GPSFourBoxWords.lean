import KiwiLean.R404.Dec24SortedAxialPaths
import KiwiLean.R404.TriangularPivotalArmEvents
/-! Sorted four-colour words for the *unrestricted* pivotal test. This is
not the alternating single-site four-arm event. Select paths by their
last landing edge after clipping to the two Nolin rhombi; their inner
and outer marked vertices do not need a prescribed color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Function MeasureTheory Filter Pivotal
open scoped ENNReal Topology
def fourPoly (s:Fin 4→Bool):Prop := (∃ i,s i=true) ∧ (∃ i,s i=false)
abbrev FourWords := {s:Fin 4→Bool // fourPoly s}

def fourCyclic (free:Bool) (k:ℕ) (s:Fin 4→Bool) : Set Config :=
 {ω| ∃ (V:Fin 4→Set Site)(P:∀ i,AxialPath 0 1 k (V i)),
   Pairwise (Disjoint on (fun i=>V i∩axialInterior 0 1 k)) ∧ (free=false → Pairwise (Disjoint on V)) ∧
   Monotone (fun i=>landingIndex 0 k (P i).last (P i).leave) ∧
   ∃ h:Fin 4,∀i z,z∈V i∩axialInterior 0 1 k→ω z=s (i+h)}

theorem four_box_covered (free:Bool) {k:ℕ} (large:2<k):
    {ω|FourBox ω 0 k}⊆⋃s:FourWords,fourCyclic free k s.val := by
  classical
  rintro ω ⟨W⟩
  let e₀:=(@finSumFinEquiv 2 2).symm
  let P:=fun i=>Classical.choice (clip_axial (c:=0) (r:=1) (t:=k) large (W.walk i)
    (W.starts i) (W.ends i).ge)
  let key:=fun i:Fin 4=>landingIndex 0 k (P (e₀ i)).last (P (e₀ i)).leave
  let e:Fin 4 ≃ Fin 2⊕Fin 2 := (Tuple.sort key).trans e₀
  let color:Fin 2⊕Fin 2→Bool:=Sum.elim (fun _=>true) (fun _=>false)
  let s:=fun i=>color (e i)
  have both:fourPoly s:=⟨⟨e.symm (.inl 0),by simp [s,color]⟩,⟨e.symm (.inr 0),by simp [s,color]⟩⟩
  apply mem_iUnion.mpr
  refine ⟨⟨s,both⟩,fun i=>W.region (e i),fun i=>P (e i),?_,?_,Tuple.monotone_sort key,0,?_⟩
  · intro i j h;exact (W.disjoint (e.injective.ne h)).mono inter_subset_left inter_subset_left
  · intro _ i j h;exact W.disjoint (e.injective.ne h)
  · intro i x hx
    have H:∀v:Fin 2 ⊕ Fin 2,x∈W.region v→ω x=color v:=by
      rintro (a|a) h <;> exact (W.colored _ h).1
    simpa only [s,add_zero] using H (e i) hx.1

#print axioms four_box_covered
end KiwiLean.R404.Triangular.OrdinaryArms
end

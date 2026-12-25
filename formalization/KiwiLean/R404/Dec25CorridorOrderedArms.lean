import KiwiLean.R404.Dec23NolinRhombusWords
import Mathlib.Order.Preorder.Finite
import KiwiLean.R404.TriangularClockThreads

/-! Ordinary coloured arms read at their *inner* boundary, in its actual
geometric cyclic order (the explicit `rimKey` of the lattice rhombus).
No nonintersection test on pairs of outer-boundary contacts is imposed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock
open scoped Classical

structure InnerOrdered (s:ℕ) (T:Set Site) (u:Config) where
  phase : Bool
  start : Fin 4 → Site
  rim : ∀ i,latticeDist 0 (start i)=s+1
  order : StrictMono (fun i=>Nolin.rimKey (s+1) (start i))
  trace : Fin 4 → Set Site
  off : Pairwise fun i j=>Disjoint (trace i) (trace j)
  color : ∀i q,q∈trace i → q∉boxAround 0 s ∧ u q=parityColor phase i
  walk : ∀i,∃t∈T,Walk (trace i) (start i) t

/-- All changes in this event are strictly inside the free inner hole. -/
def freeHole (s:ℕ) (T:Set Site) :=
  {u:Config|∃v:Config,EqOn u v (boxAround 0 s)ᶜ ∧ v∈alternating T}

theorem eventual_spoke_phase {σ:Equiv.Perm (Fin 4)} {x:Fin 4→Site} {s:ℕ}
    (ordered:StrictMono (fun i=>Nolin.rimKey (s+1) (x i)))
    (test:∃τ:Equiv.Perm (Fin 4),StrictMono (fun i=>Nolin.rimKey (s+1) (x (σ (τ i)))) ∧
       ∃c:Bool,∀i,parityColor true (τ i)=parityColor c i) (wanted:Bool):
    ∃b:Bool,∀i,parityColor b i=parityColor wanted (σ i) := by
  obtain ⟨τ,h,c,col⟩:=test
  have monotone:StrictMono (fun i=>σ (τ i)):=fun i j ij=>ordered.lt_iff_lt.mp (h ij)
  have id' (i:Fin 4):σ (τ i)=i := congrFun monotone.eq_id i
  have match' (i:Fin 4):parityColor true i=parityColor c (σ i):=by
    have H:=col (τ.symm i)
    rw [τ.apply_symm_apply] at H
    have X:=id' (τ.symm i)
    rw [τ.apply_symm_apply] at X
    exact H.trans (congrArg (parityColor c) X.symm)
  rcases Bool.eq_or_eq_not c wanted with rfl|e
  · exact ⟨true,match'⟩
  refine ⟨false,fun i=>?_⟩
  have flip (v:Bool)(k:Fin 4):parityColor (!v) k = !(parityColor v k):=by cases v <;> fin_cases k <;> rfl
  change parityColor (!true) i = _
  rw [flip,match' i,e,flip,Bool.not_not]

theorem paint_parts (V:Fin 4→Set Site)(off:Pairwise fun i j=>Disjoint (V i) (V j))
    (b:Bool) : ∃u:Config,∀i q,q∈V i→u q=parityColor b i := by
  refine ⟨fun q=>decide (∃ i,q∈V i ∧ parityColor b i=true),?_⟩
  intro i q h
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine ⟨?_,fun c=>⟨i,h,c⟩⟩
  rintro ⟨j,hj,c⟩
  have same:i=j:=by_contra fun neq=>disjoint_left.mp (off neq) h hj
  exact same.symm ▸ c

#print axioms eventual_spoke_phase
#print axioms paint_parts
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

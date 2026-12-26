import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.Set.Finite.Lattice
/-! # Dense separation of sheets and the entire exceptional-fibre lifting square
A finite family of distinct local sections with genuinely distinct pointed
pair reads can coincide nowhere on a whole open patch. Finite intersection of
their open dense complements gives a simultaneous separation, without
root/discriminant estimates. For a proper semiconjugacy, generic surjectivity
on the fibres extends to *every* singular fibre by openness and compactness. -/
namespace KiwiLean.R405
open Set Filter Function Topology
noncomputable section

private theorem finite_open_dense_meet {B I:Type*} [TopologicalSpace B]
    (T:Finset I) (O:I→Set B) (op:∀i,IsOpen (O i)) (den:∀i,Dense (O i)) :
    Dense {b:B|∀i∈T,b∈O i} := by
  classical
  induction T using Finset.induction_on with
  | empty=>simp
  | insert i T hi ih=>
    have H: {b:B|∀j∈insert i T,b∈O j}=O i∩{b:B|∀j∈T,b∈O j}:=by ext b;simp
    rw [H]
    exact (den i).inter_of_isOpen_left ih (op i)

/-- The section must read full neighborhoods in the true source, not a
closed or lower-dimensional neighborhood on a single test curve. -/
theorem pointed_finite_sections_separate {X Y Z B I:Type*} [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace Z] [T2Space Z] [Finite I]
    (p:X→Y) (g:X→Z) (cg:Continuous g) (base:B→Y) (s:I→B→X)
    (sec:∀i b,p (s i b)=base b) (full:∀i b,Filter.map (s i) (𝓝 b)=𝓝 (s i b))
    (distinct:∀b,Injective (fun i=>s i b))
    (prim:Injective (fun x:X=>Filter.map (fun t=>(p t,g t)) (𝓝 x))) :
    Dense {b:B|Injective (fun i=>g (s i b))} := by
  classical
  let _:=Fintype.ofFinite I
  let O (q:I×I):Set B:={b|q.1=q.2 ∨ g (s q.1 b)≠g (s q.2 b)}
  have cs (i:I):Continuous (s i):=continuous_iff_continuousAt.mpr fun b=>(full i b).le
  have op (q:I×I):IsOpen (O q) := by
    by_cases h:q.1=q.2
    · simp [O,h]
    · have eq:O q=({b:B|g (s q.1 b)=g (s q.2 b)}:Set B)ᶜ:=by ext b;simp [O,h]
      rw [eq]
      exact (isClosed_eq (cg.comp (cs q.1)) (cg.comp (cs q.2))).isOpen_compl
  have den (q:I×I):Dense (O q) := by
    apply dense_iff_inter_open.mpr
    intro W ow nw
    by_contra er
    obtain ⟨b,hb⟩:=nw
    have ne:q.1≠q.2:=fun e=>er ⟨b,hb,Or.inl e⟩
    have eq:∀u∈W,g (s q.1 u)=g (s q.2 u):=fun u hu=>by
      by_contra d
      exact er ⟨u,hu,Or.inr d⟩
    let F (t:X):=(p t,g t)
    have E:F∘s q.1 =ᶠ[𝓝 b] F∘s q.2 :=by
      filter_upwards [ow.mem_nhds hb] with u hu
      exact Prod.ext ((sec _ _).trans (sec _ _).symm) (eq u hu)
    have L:Filter.map F (𝓝 (s q.1 b))=Filter.map F (𝓝 (s q.2 b)):=by
      rw [←full q.1 b,←full q.2 b, Filter.map_map, Filter.map_map]
      exact Filter.map_congr E
    exact ne (distinct b (prim L))
  have D:=finite_open_dense_meet (Finset.univ:Finset (I×I)) O op den
  apply D.mono
  intro b hb i j e
  exact (hb (i,j) (Finset.mem_univ _)).resolve_right (not_not.mpr e)

/-- The closed image of (p,g) inside the original product contains the
*whole* fibre product f (w)=p (y); in particular not just its unbranched
and smooth points. No selecting limits of ramified branches is needed. -/
theorem every_fibre_surjects_of_generic {X Y:Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (p:X→Y) (g:X→X) (f:Y→Y)
    (cp:Continuous p) (cg:Continuous g) (cf:Continuous f) (op:IsOpenMap p)
    {G:Set Y} (dense:Dense G)
    (good:∀w∈G,∀ y:X,p y=f w→∃x:X,p x=w ∧ g x=y) :
    ∀w y,p y=f w→∃x:X,p x=w ∧ g x=y := by
  let pair (x:X):Y×X:=(p x,g x)
  have closed:IsClosed (range pair):=(isCompact_range (cp.prodMk cg)).isClosed
  intro w y val
  suffices H:(w,y)∈range pair by
    obtain ⟨x,xe⟩:=H
    exact ⟨x,congrArg Prod.fst xe,congrArg Prod.snd xe⟩
  by_contra no
  obtain ⟨V,U,oV,wV,oU,yU,away⟩:=mem_nhds_prod_iff'.mp (closed.isOpen_compl.mem_nhds no)
  have oy:IsOpen (p '' U):=op _ oU
  have wx:w∈V∩f ⁻¹' (p '' U):=⟨wV,⟨y,yU,val⟩⟩
  obtain ⟨v,goodv,hv⟩:=dense.exists_mem_open (oV.inter (oy.preimage cf)) ⟨w,wx⟩
  obtain ⟨z,hz,ve⟩:=hv.2
  obtain ⟨x,xe,gx⟩:=good _ goodv z ve
  exact (away (show (v,z)∈V ×ˢ U from ⟨hv.1,hz⟩)) ⟨x,Prod.ext xe gx⟩

#print axioms pointed_finite_sections_separate
#print axioms every_fibre_surjects_of_generic
end
end KiwiLean.R405

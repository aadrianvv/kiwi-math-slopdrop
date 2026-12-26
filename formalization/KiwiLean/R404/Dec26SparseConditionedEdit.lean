import KiwiLean.R404.Dec26MarkedPatchExterior
import KiwiLean.R404.Dec23ArmPriceReads

/-! If all uncertainty about an observer is confined to a rare event
measurable strictly outside the marked cores, an arbitrary positive
event inside the cores costs no inverse probability. The sharp bound
is one copy of the rare-event price (not even twice that price). -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.MarkedEditing
open Set MeasureTheory RimRead KiwiLean.R398.Arm
open scoped Classical

private theorem indep {p:Set.Icc (0:ℝ) 1}{U V:Set Site}{E F:Set Config}
    (uf:U.Finite)(vf:V.Finite)(sep:Disjoint U V)(re:ReadsColors U E)(rf:ReadsColors V F):
    (siteLaw p).real (E∩F)=(siteLaw p).real E*(siteLaw p).real F:=
  Pivotal.measureReal_inter_of_reads p uf vf sep (fun _ _ h=>re (fun {x} hx=>h x hx))
    (fun _ _ h=>rf (fun {x} hx=>h x hx))

theorem conditional_exterior_bracket {p:Set.Icc (0:ℝ) 1}{U V:Set Site}{G F B E:Set Config}
    (uf:U.Finite)(vf:V.Finite)(sep:Disjoint U V)(g:ReadsColors U G)(f:ReadsColors V F)
    (b:ReadsColors V B)(agree:∀w,w∉B→(w∈E ↔ w∈F))(pos:0<(siteLaw p).real G):
    |(siteLaw p).real (G∩E)/(siteLaw p).real G-(siteLaw p).real E|≤(siteLaw p).real B:=by
  let L:=F\B
  have lf:ReadsColors V L:=fun {_ _} eq=>and_congr (f eq) (not_congr (b eq))
  have split:=indep (p:=p) uf vf sep g lf
  have cost:=indep (p:=p) uf vf sep g b
  have le:L⊆E:=fun w h=>(agree w h.2).mpr h.1
  have hi:E⊆L∪B:=by
    intro w h
    by_cases inB:w∈B
    · exact Or.inr inB
    exact Or.inl ⟨(agree w inB).mp h,inB⟩
  let μ:=siteLaw p
  have l1:μ.real L≤μ.real E:=measureReal_mono le
  have u1:μ.real E≤μ.real L+μ.real B:=(measureReal_mono hi).trans (measureReal_union_le ..)
  have l2:μ.real L≤μ.real (G∩E)/μ.real G:=by
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm,←split]
    exact measureReal_mono (inter_subset_inter Subset.rfl le)
  have ins:G∩E⊆(G∩L)∪(G∩B):=fun _ h=>(hi h.2).elim (fun l=>Or.inl ⟨h.1,l⟩) (fun r=>Or.inr ⟨h.1,r⟩)
  have u2:μ.real (G∩E)/μ.real G≤μ.real L+μ.real B:=by
    apply (div_le_iff₀ pos).mpr
    calc μ.real (G∩E) ≤ _ := measureReal_mono ins
         _ ≤ μ.real (G∩L)+μ.real (G∩B) := measureReal_union_le .. 
         _ = (μ.real L+μ.real B)*μ.real G :=by rw [split,cost,←mul_add,mul_comm]
  exact abs_le.mpr ⟨by linarith only [l2,u1],by linarith only [u2,l1]⟩

def decision {I:Type*}(D P Q:I→Set Site)(b:I→Bool)(score:(I→Bool)→Prop):Set Config:=
  {w|score (fun i=>decide (w∈colourCross (D i) (P i) (Q i) (b i)))}

private theorem cross_reads (D P Q:Set Site)(b:Bool): ReadsColors D (colourCross D P Q b):=by
  intro u v eq
  have colour:D∩{z|u z=b}=D∩{z|v z=b}:=by
    ext z; by_cases hz:z∈D
    · simp [hz,eq hz]
    simp [hz]
  change across _ P Q ↔ across _ P Q
  rw [colour]

theorem decision_reads {I:Type*}{D P Q:I→Set Site}{b:I→Bool}{score:(I→Bool)→Prop}{V:Set Site}
    (dom:∀i,D i⊆V):ReadsColors V (decision D P Q b score):=by
  intro u v eq
  change score _ ↔ score _
  have f:(fun i=>decide (u∈colourCross (D i) (P i) (Q i) (b i)))=
      (fun i=>decide (v∈colourCross (D i) (P i) (Q i) (b i))):=by
    funext i; exact Bool.decide_congr ((cross_reads ..).mono (dom i) eq)
  rw [f]

theorem sparse_conditional_comparison {I:Type*}[Finite I](C:Finset Site){a b:ℕ}(ab:a+1≤b)
    (sp:∀i∈C,∀j∈C,i≠j→a+(b+1)<latticeDist i j)
    (D P Q:I→Set Site)(col:I→Bool)(score:(I→Bool)→Prop)(fin:∀j,(D j).Finite)
    (far:∀j,∀i∈C,∀x∈P j,∀y∈Q j,x∉boxAround i b ∨ y∉boxAround i b)
    {G:Set Config}(g:ReadsColors (patches C a) G)(pos:0<(siteLaw critical).real G):
    |(siteLaw critical).real (G∩decision D P Q col score)/(siteLaw critical).real G-
      (siteLaw critical).real (decision D P Q col score)|≤(siteLaw critical).real (escaped C a b):=by
  let V:=(⋃j,D j\patches C a)∪shadows C a b
  let F:=decision (fun j=>D j\patches C a) P Q col score
  have vf:V.Finite:=(finite_iUnion (fun j=>(fin j).sdiff)).union (shadows_finite ..)
  have sep:Disjoint (patches C a) V:=by
    apply disjoint_left.mpr;intro z hz h
    rcases h with d|e
    · obtain ⟨_,_,no⟩:=mem_iUnion.mp d;exact no hz
    exact disjoint_left.mp (patches_disjoint_shadows sp) hz e
  apply conditional_exterior_bracket (F:=F) (patches_finite ..) vf sep g
    (decision_reads (fun j _ h=>Or.inl (mem_iUnion.mpr ⟨j,h⟩)))
    ((escaped_exterior ab).mono subset_union_right) _ pos
  intro w clean
  change score _ ↔ score _
  have f:(fun j=>decide (w∈colourCross (D j) (P j) (Q j) (col j)))=
      (fun j=>decide (w∈colourCross (D j\patches C a) (P j) (Q j) (col j))):=by
    funext j; exact Bool.decide_congr (punctured_read_exact (far j) clean)
  rw [f]

#print axioms conditional_exterior_bracket
#print axioms sparse_conditional_comparison
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.MarkedEditing
end

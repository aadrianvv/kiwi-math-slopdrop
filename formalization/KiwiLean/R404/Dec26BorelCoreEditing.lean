import KiwiLean.R404.Dec23ArmPriceReads
import KiwiLean.R404.TriangularCylinderHarris

/-! Disjoint sigma-fields of the original iid triangular site field,
including unbounded test supports. Positivity, not a lower comparator
for the probability of the condition, suffices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.MarkedEditing
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal Classical

private theorem measurable_fillBits (U:Set Site):Measurable (Pivotal.fillBits U):=by
  apply Measurable.of_eval;intro z
  by_cases here:z∈U
  · simpa only [Pivotal.fillBits,dite_eq_left here] using measurable_pi_apply (X:=fun _:U=>Bool) (⟨z,here⟩:U)
  simpa only [Pivotal.fillBits,dite_eq_right here] using (measurable_const (a:=false):Measurable (fun _:(U→Bool)=>false))

theorem disjoint_borel_reads {p:Set.Icc (0:ℝ) 1}{U V:Set Site}{E F:Set Config}
    (dis:Disjoint U V)(re:ReadsColors U E)(rf:ReadsColors V F)(me:MeasurableSet E)(mf:MeasurableSet F):
    (siteLaw p).real (E∩F)=(siteLaw p).real E*(siteLaw p).real F:=by
  have e:Pivotal.ReadsSites U E:=fun _ _ h=>re (fun {x} hx=>h x hx)
  have f:Pivotal.ReadsSites V F:=fun _ _ h=>rf (fun {x} hx=>h x hx)
  have independent:=iIndepFun.indepFun_set U V dis (independent_site_bits p) (fun q=>measurable_pi_apply q)
  rw [e.preimage,f.preimage]
  simp only [measureReal_def,←ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact independent.meas_inter ⟨_,me.preimage (measurable_fillBits U),rfl⟩ ⟨_,mf.preimage (measurable_fillBits V),rfl⟩

theorem conditional_borel_bracket {p:Set.Icc (0:ℝ) 1}{U V:Set Site}{G F B E:Set Config}
    (sep:Disjoint U V)(g:ReadsColors U G)(f:ReadsColors V F)(b:ReadsColors V B)
    (mg:MeasurableSet G)(mf:MeasurableSet F)(mb:MeasurableSet B)
    (agree:∀w,w∉B→(w∈E ↔ w∈F))(pos:0<(siteLaw p).real G):
    |(siteLaw p).real (G∩E)/(siteLaw p).real G-(siteLaw p).real E|≤(siteLaw p).real B:=by
  let L:=F\B
  have lf:ReadsColors V L:=fun {_ _} eq=>and_congr (f eq) (not_congr (b eq))
  have split:=disjoint_borel_reads (p:=p) sep g lf mg (mf.diff mb)
  have cost:=disjoint_borel_reads (p:=p) sep g b mg mb
  have le:L⊆E:=fun w h=>(agree w h.2).mpr h.1
  have hi:E⊆L∪B:=by
    intro w h
    by_cases inB:w∈B
    · exact Or.inr inB
    exact Or.inl ⟨(agree w inB).mp h,inB⟩
  let μ:=siteLaw p
  have low:μ.real L≤μ.real E:=measureReal_mono le
  have high:μ.real E≤μ.real L+μ.real B:=(measureReal_mono hi).trans (measureReal_union_le ..)
  have condlow:μ.real L≤μ.real (G∩E)/μ.real G:=by
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm,←split]
    exact measureReal_mono (inter_subset_inter Subset.rfl le)
  have ins:G∩E⊆(G∩L)∪(G∩B):=fun _ h=>(hi h.2).elim (fun l=>Or.inl ⟨h.1,l⟩) (fun r=>Or.inr ⟨h.1,r⟩)
  have condhigh:μ.real (G∩E)/μ.real G≤μ.real L+μ.real B:=by
    apply (div_le_iff₀ pos).mpr
    calc μ.real (G∩E) ≤ _ := measureReal_mono ins
         _ ≤ μ.real (G∩L)+μ.real (G∩B) := measureReal_union_le ..
         _ = (μ.real L+μ.real B)*μ.real G :=by rw [split,cost,←mul_add,mul_comm]
  exact abs_le.mpr ⟨by linarith only [condlow,high],by linarith only [condhigh,low]⟩

#print axioms disjoint_borel_reads
#print axioms conditional_borel_bracket
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.MarkedEditing
end

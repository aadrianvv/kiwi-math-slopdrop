import KiwiLean.R404.Dec23PeriodicTorusRusso
import KiwiLean.R404.Dec23PeriodicGateProduct
/-! Genuine product price at one pivotal, simultaneously with any number
of separated marked one-arms. The optional local test covers microscopic
sites: one can discard a tag or the pivotal chart at unit distances
without forcing its original Bernoulli coordinate to be open. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Function MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators

theorem tagged_site_price {Γ ι:Type*} [AddCommGroup Γ](π:Site→+Γ)(tags:ι→Site)(x:Γ)(p:Icc (0:ℝ) 1)
    (I:Finset ι)(r:ι→ℕ)(v:ι→ι){U:Set Site}{L:Set Config}
    (loc:togetherFlag π tags x⊆{w|broadcast π w∈L})(localFinite:U.Finite)(read:ReadsSites U L)
    (away:∀j∈I,Disjoint (boxAround (tags j) (r j)) (π ⁻¹' {π (tags (v j))}))
    (avoid:∀j∈I,∀y∈boxAround (tags j) (r j),π y≠x)(positive:∀j∈I,0<r j)
    (separate:(I:Set ι).PairwiseDisjoint (fun j=>boxAround (tags j) (r j)))
    (off:Disjoint U (masks (fun j=>boxAround (tags j) (r j)) I))
    (inj:Set.InjOn π (U∪masks (fun j=>boxAround (tags j) (r j)) I)):
    (quotientBits Γ p).real (togetherFlag π tags x)≤
      (siteLaw p).real L*∏j∈I,(siteLaw p).real (fullPlaneArm (tags j) (r j)):=by
  let D(j:ι):Set Site:=boxAround (tags j) (r j)
  let E(j:ι):Set Config:=fullPlaneArm (tags j) (r j)
  have f(j:ι)(_hj:j∈I):(D j).Finite:=finite_boxAround _ _
  have g(j:ι)(_hj:j∈I):ReadsSites (D j) (E j):=reads_fullPlaneArm _ _
  have inc:togetherFlag π tags x⊆{w|broadcast π w∈L∩tests E I}:=by
    intro w flag
    refine ⟨loc flag,?_⟩
    intro j hj
    exact open_tag_on_original π tags w x flag.1 j (v j) (positive j hj) (away j hj) (avoid j hj)
  have a:=chart_pair π localFinite (finite_masks D I f) inj off read (all_reads D E I g) p
  apply (measureReal_mono inc (measure_ne_top _ _)).trans_eq
  exact a.trans (congrArg (fun z=>(siteLaw p).real L*z) (planar_gate_product p D E I f separate g))

theorem tagged_four_price {Γ ι:Type*} [AddCommGroup Γ](π:Site→+Γ)(tags:ι→Site)(x:Site)(p:Icc (0:ℝ) 1)
    (I:Finset ι)(r:ι→ℕ)(v:ι→ι){t:ℕ}(t2:2≤t)(ap:∀j,Disjoint (boxAround x (t+1)) (π ⁻¹' {π (tags j)}))
    (away:∀j∈I,Disjoint (boxAround (tags j) (r j)) (π ⁻¹' {π (tags (v j))}))
    (avoid:∀j∈I,∀y∈boxAround (tags j) (r j),π y≠π x)(positive:∀j∈I,0<r j)
    (separate:(I:Set ι).PairwiseDisjoint (fun j=>boxAround (tags j) (r j)))
    (off:Disjoint (boxAround x t) (masks (fun j=>boxAround (tags j) (r j)) I))
    (inj:Set.InjOn π (boxAround x t∪masks (fun j=>boxAround (tags j) (r j)) I)):
    (quotientBits Γ p).real (togetherFlag π tags (π x))≤(siteLaw p).real {w|FourBox w x t}*
      ∏j∈I,(siteLaw p).real (fullPlaneArm (tags j) (r j)):=
  tagged_site_price π tags (π x) p I r v (together_flag_four π tags x t2 ap (inj.mono subset_union_left))
    (finite_boxAround _ _) (reads_fourBox _ _) away avoid positive separate off inj

#print axioms tagged_site_price
#print axioms tagged_four_price
end KiwiLean.R404.Triangular.PeriodicPlateau
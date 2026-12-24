import KiwiLean.R404.Dec23PeriodicMajorityReroute
import KiwiLean.R404.Dec23PeriodicCostCutoff
/-! Remove the torus in every bias regime, even in the presence of a giant
or infinite open component. Every marked vertex still pays its genuinely
independent microscopic one-arm. The cutoff loss is exponentially small
in the number of admissible annuli and uniform in the Bernoulli parameter. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators

theorem arbitrary_bias_tagged_cutoff :
    ∃q:ℝ,0<q ∧ q≤1 ∧ ∀{Γ ι:Type*} [AddCommGroup Γ](π:Site→+Γ)(u:ι→Site)(z:ι)(p:Icc (0:ℝ) 1)
      (I:Finset ι)(r:ι→ℕ)(v:ι→ι){t n N:ℕ},20≤t→annularTrialScale t n≤N→
      Set.InjOn π (boxAround (u z) N)→(∀j,u j∈boxAround (u z) (t/4))→
      masks (fun j=>boxAround (u j) (r j)) I⊆boxAround (u z) (t/4)→
      (∀j∈I,Disjoint (boxAround (u j) (r j)) (π ⁻¹' {π (u (v j))}))→
      (∀j∈I,0<r j)→(I:Set ι).PairwiseDisjoint (fun j=>boxAround (u j) (r j))→
      |(quotientBits Γ p).real (periodicRoot π (u z) u)-(siteLaw p).real (planeRoot (u z) u)|≤
        (∏j∈I,(siteLaw p).real (fullPlaneArm (u j) (r j)))*(1-q)^n:=by
  obtain ⟨q,qp,q1,ringBudget⟩:=uniform_many_rings
  refine ⟨q,qp,q1,?_⟩
  intro Γ ι _ π u z p I r v t n N wide fits chart marks inner far positive separate
  let c:=u z
  let D (j:ι):Set Site:=boxAround (u j) (r j)
  let A (j:ι):Set Config:=fullPlaneArm (u j) (r j)
  let U:=boxAround c N
  let V:=allTrialBits c t n
  let H:=noRing c t n
  have tN:t≤N:=(Nat.le_mul_of_pos_right _ (by positivity:0<(4:ℕ)^n)).trans fits
  have small:masks D I⊆U:=fun y hy=>(show latticeDist c y≤t/4 from inner hy).trans (by omega)
  have f (j:ι)(_hj:j∈I):(D j).Finite:=finite_boxAround _ _
  have g (j:ι)(_hj:j∈I):Pivotal.ReadsSites (D j) (A j):=reads_fullPlaneArm _ _
  have scale (i:Fin n):t≤annularTrialScale t i.val:=Nat.le_mul_of_pos_right _ (by positivity)
  have last (i:Fin n):annularTrialScale t i.val≤N:=(annularTrialScale_mono t i.isLt.le).trans fits
  have vU:V⊆U:=by
    intro x h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact (show latticeDist c x≤annularTrialScale t i.val from hi.2).trans (last i)
  have off:Disjoint (masks D I) V:=by
    refine Set.disjoint_left.mpr ?_
    intro x h d
    obtain ⟨i,present⟩:=mem_iUnion.mp d
    have low:(annularTrialScale t i.val)/2≤latticeDist c x:=present.1
    have high:latticeDist c x≤t/4:=inner h
    have tS:=scale i
    omega
  have hRead:Pivotal.ReadsSites U (tests A I∩H):=by
    intro w b eq
    exact and_congr (all_reads D A I g w b (fun y hy=>eq y (small hy))) (failure_reads c t n w b (fun y hy=>eq y (vU hy)))
  have reconnect (i:Fin n):=
    ring_seals_both_models π u z (c:=c) chart (wide.trans (scale i)) (last i) (fun j=>
         (show latticeDist c (u j)≤t/4 from marks j).trans (Nat.div_le_div_right (scale i)))
  have cost: |(quotientBits Γ p).real (periodicRoot π c u)-(siteLaw p).real (planeRoot c u)|≤(siteLaw p).real (tests A I∩H):=by
    apply single_local_discrepancy π c u (finite_boxAround _ _) chart p hRead
    · intro w root
      by_cases good:w∈boundedRoot U c u
      · exact Or.inl good
      refine Or.inr ⟨?_,?_⟩
      · intro j hj
        have away:u (v j)∉D j:=fun h=>Set.disjoint_left.mp (far j hj) h rfl
        exact ⟨u (v j),(Nat.lt_of_not_ge away).le,(root j).symm.trans (root (v j))⟩
      · exact mem_iInter.mpr (fun i found=>good ((reconnect i).1 w root found))
    · intro w root
      by_cases good:broadcast π w∈boundedRoot U c u
      · exact Or.inl good
      refine Or.inr ⟨?_,?_⟩
      · intro j hj
        have links:=(together_iff_root π u z w).mpr root
        exact (link_tag_gates π w (u j) {π (u (v j))} (s:=1) le_rfl (positive j hj) (far j hj) (links j (v j))).1
      · exact mem_iInter.mpr (fun i found=>good ((reconnect i).2 w root found))
  rw [measureReal_inter_of_reads p (finite_masks D I f) (finite_allTrialBits c t n) off (all_reads D A I g) (failure_reads c t n),planar_gate_product p D A I f separate g] at cost
  exact cost.trans (mul_le_mul_of_nonneg_left (ringBudget p c t n wide) (Finset.prod_nonneg (fun _ _=>measureReal_nonneg)))

#print axioms arbitrary_bias_tagged_cutoff
end KiwiLean.R404.Triangular.PeriodicPlateau
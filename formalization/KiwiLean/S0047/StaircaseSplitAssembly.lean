import KiwiLean.S0047.StaircaseCyclicInduction
import KiwiLean.S0047.StaircaseTwoRowBoundary
import KiwiLean.S0047.CriticalHookPieriShapes
import KiwiLean.S0047.RankedReduction

/-! Exact assembly of the un-enlarged staircase family: the two regular base
checks and the one actual exceptional hook exhaust the hypotheses. In
particular, regular cyclic support is not silently assigned to the exceptional
hook, and no invariance in the target under transpose is used. -/
namespace KiwiLean.S0047
open OAI.Saxl CriticalHook
noncomputable section

lemma skinny_hook_label {N m:ℕ} (hm:0<m) (lt:m-1<N) (μ:YoungDiagram)
    (card:μ.card=N) (W:μ.rowLen 0=m) (A:(1,1)∉μ) :
    μ=partitionDiagram (conjugateHook N (m-1) lt) := by
  have pos : 0<μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (show 0<μ.rowLen 0 by omega))
  have thin (i:ℕ) : μ.rowLen (i+1)≤1:=by
    apply le_of_not_gt
    intro L
    have bound : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    exact A (μ.up_left_mem bound le_rfl (YoungDiagram.mem_iff_lt_rowLen.mpr L))
  have rows:=rows_of_skinny μ pos thin
  have sz:μ.rowLen 0+(μ.colLen 0-1)=N:=by simpa only [rows,card,List.sum_cons,List.sum_replicate_nat,Nat.mul_one] using μ.sum_rowLens_eq_card
  have dim:μ.colLen 0-1=N-(m-1)-1:=by omega
  apply YoungDiagram.equivListRowLens.injective;apply Subtype.ext
  change μ.rowLens=(YoungDiagram.ofPartition (conjugateHook N (m-1) lt)).rowLens
  rw [rows,hook_rows,dim,W,show m-1+1=m by omega]

/-- Every actual required Specht label at any regular staircase, including
the true sign location and the three zero exterior multiplicities. -/
theorem staircase_optimal_of_regular_and_hook {m:ℕ} (hm:8≤m)
    (base:Cut.CyclicRegularLevel m) (hook:∀p,0<hookRank m (m-1) p) :
    OptimalSplitSource (stairTableau m) := by
  have ge:10≤(staircase m).card:=by
    obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le hm
    have H:=staircase_card_double m;rw [e] at H ⊢;nlinarith
  apply (optimal_iff_double_required ge _ (staircase_transpose m)).mpr
  intro μ t req
  obtain ⟨hq,hw,h2⟩:=req
  have deg:μ.card=(staircase m).card:=by simpa using (Fintype.card_congr t).symm
  have pos:0<μ.colLen 0:=by
    by_contra! ez
    have Z:=rowPrefix_eq_card μ (k:=0) (by omega)
    simp [rowPrefix,deg] at Z;omega
  have wpos:0<μ.rowLen 0:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr pos)
  by_cases ht:μ.colLen 0≤2
  · have eq:μ.colLen 0=2:=by omega
    exact staircase_two_row_boundary m hm t ht (by omega) _
  · have h3:(2,0)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have w2:(0,1)∈μ:=YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    by_cases hcrit:(1,1)∈μ ∨ μ.rowLen 0≠m
    · have R : ∀p,0<signedMultiplicity (stairTableau m) t p:=by
        intro p;obtain ⟨f,z⟩:=base μ ⟨h3,w2,hcrit⟩ t p
        exact signedMultiplicity_of_cyclic t p f z
      exact ⟨R true,R false⟩
    · push Not at hcrit
      have lt:m-1<(staircase m).card:=level_bound (m:=m) (by omega) (by omega)
      have eq:=skinny_hook_label (by omega:0<m) lt μ deg hcrit.2 hcrit.1
      subst μ
      have G (p:Bool):Shape.Occurs (staircase m) (partitionDiagram (conjugateHook _ (m-1) lt)) p:=by
        apply Shape.Occurs.from_one (stairTableau m) (partitionTableau _)
        simpa only [hookRank,dite_eq_left lt] using hook p
      exact ⟨(G true).2 _ _ t,(G false).2 _ _ t⟩

#print axioms staircase_optimal_of_regular_and_hook
end
end KiwiLean.S0047


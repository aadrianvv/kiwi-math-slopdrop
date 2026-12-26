import KiwiLean.R033.ReverseWindowChain

/-! Any completely retained prefix of the reversed chain has the fixed
proposal law, independently of the entire cumulative suffix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverseSlab_complete (F : FBM.{0} (1/2)) {l s : ℝ} {i : ℕ}
    (cut : l ≤ reverseClock s (i+1)) (w : F.Ω) :
    (reverseSlab F l s i).path w = (reverseBlock F s i).path w := by
  ext t
  change clipBrownRead F (reverseLevel l s (i+1)) (reverseLevel l s i) t w = _
  rw [reverseLevel,reverseLevel,max_eq_right cut,max_eq_right (cut.trans (reverseClock_step s i).le),
    clipBrownRead_lt F (exp_lt_exp.mpr (reverseClock_step s i))]
  rfl

theorem reverseWindow_head (F : FBM.{0} (1/2)) {l s : ℝ} {K m : ℕ}
    (cover : reverseClock s K ≤ l) (cut : l ≤ reverseClock s m) :
    MeasurePreserving (fun w => (reverseSplit m (reverseWindowHistory F l s K w)).1)
      (reverseWindowMeasure F K) (reverseProposals F s m) := by
  have mk : m ≤ K := le_of_not_gt (fun h => (reverseClock_strictAnti s h).not_ge (cover.trans cut))
  let a := fun i : Fin m => (⟨i.val,i.isLt.trans_le mk⟩ : Fin K)
  have inj : Function.Injective a := fun _ _ h => Fin.ext (congrArg (@Fin.val K) h)
  let g := fun i : Fin m => (reverseBlock F s i.val).path
  have mg (i) : Measurable (g i) := (reverseBlock F s i.val).path_meas
  have ind : iIndepFun (fun (i : Fin K) (w : Fin K → F.Ω) => w i) (reverseWindowMeasure F K) :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have iid := (ind.precomp inj).comp g mg
  have eq : (fun w => (reverseSplit m (reverseWindowHistory F l s K w)).1) =
      fun w i => g i (w (a i)) := by
    funext w i
    exact (reverseWindowHistory_row F l s w (a i)).trans
      (reverseSlab_complete F (cut.trans ((reverseClock_strictAnti s).antitone i.isLt)) _)
  have law (i : Fin m) : MeasurePreserving (fun w => g i (w (a i))) (reverseWindowMeasure F K)
      (reverseBlock F s i.val).rowMeasure :=
    (MeasurePreserving.mk (mg i) rfl).comp (measurePreserving_eval _ (a i))
  rw [eq]
  exact ⟨Measurable.of_eval (fun i => (law i).measurable),
    (iid.hasLaw_pi (fun i => (law i).hasLaw)).map_eq⟩

theorem reverseWindow_product (F : FBM.{0} (1/2)) {l s : ℝ} {K m : ℕ}
    (cover : reverseClock s K ≤ l) (cut : l ≤ reverseClock s m) :
    ∃ σ : Measure ReverseHistory, IsProbabilityMeasure σ ∧
      MeasurePreserving (reverseSplit m ∘ reverseWindowHistory F l s K)
        (reverseWindowMeasure F K) ((reverseProposals F s m).prod σ) := by
  let R := reverseSplit m ∘ reverseWindowHistory F l s K
  let W := reverseWindowMeasure F K
  have ind : iIndepFun (fun (i : Fin K) (w : Fin K → F.Ω) => w i) W :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have p := reverseWindow_head F cover cut
  have mr : Measurable R := (reverseSplit_continuous m).measurable.comp (reverseWindowHistory_meas ..)
  have q := measurable_snd.comp mr
  have ip : IndepFun (Prod.fst ∘ R) (Prod.snd ∘ R) W := by
    refine independent_coordinate_factors ind (A := {i | i.val < m}) (B := {i | m ≤ i.val})
      (Set.disjoint_left.mpr fun i h h' => (not_lt.mpr (show m ≤ i.val from h')) h)
      p.measurable q ?_ ?_
    · intro x y he
      have mk : m ≤ K := le_of_not_gt (fun h => (reverseClock_strictAnti s h).not_ge (cover.trans cut))
      funext i
      let k : Fin K := ⟨i.val,i.isLt.trans_le mk⟩
      exact (reverseWindowHistory_row F l s x k).trans
        ((congrArg (reverseSlab F l s k.val).path (he k i.isLt)).trans
          (reverseWindowHistory_row F l s y k).symm)
    · intro x y he
      funext j
      change reverseWindowHistory F l s K x (m+j) = reverseWindowHistory F l s K y (m+j)
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : m+j ≤ i.val
      · rw [he i (show m ≤ i.val from (Nat.le_add_right ..).trans h)]
      · simp only [ite_eq_right h]
  have push : MeasurePreserving (Prod.snd ∘ R) W (W.map (Prod.snd ∘ R)) := ⟨q,rfl⟩
  exact ⟨_,(Measure.isProbabilityMeasure_map_iff q.aemeasurable).mpr inferInstance,mr,
    (ip.hasLaw_prod p.hasLaw push.hasLaw).map_eq⟩

#print axioms reverseWindow_product
end KiwiLean.R033

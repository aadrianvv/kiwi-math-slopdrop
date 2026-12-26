import KiwiLean.R033.ReverseWindowLaw
import KiwiLean.R033.ReverseWindowProduct

/-! The two path contributions on either side of any complete reverse
cut are independent Gaussian windows. A clipped lower end is allowed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem window_row_eq {a b c d : ℝ} (L : PathLaw (windowKernel a b))
    (Q : PathLaw (windowKernel c d)) (h : a = c) (k : b = d) : L.rowMeasure = Q.rowMeasure := by
  subst c d
  exact L.path_law_unique Q

theorem reverseWindow_suffix (F : FBM.{0} (1/2)) {l s : ℝ} {K m : ℕ}
    (wide : l ≤ reverseClock s 1) (cover : reverseClock s K ≤ l) (cut : l ≤ reverseClock s m)
    (L : PathLaw (windowKernel (exp l) (exp (reverseClock s m)))) :
    MeasurePreserving (reverseAt m ∘ reverseWindowHistory F l s K)
      (reverseWindowMeasure F K) L.rowMeasure := by
  let d := fun i : ℕ => reverseLevel l s (max m i)
  have dn (i) : d (i+1) ≤ d i := reverseLevel_anti l s (max_le_max le_rfl (Nat.le_succ i))
  let B : ∀ i, PathLaw (windowKernel (d (i+1)) (d i)) :=
    fun i => clipBrownWindow F (reverseLevel_pos ..) (dn i)
  let Z := fun (w : Fin K → F.Ω) (i : Fin K) => (B i.val).path (w i)
  have pres : MeasurePreserving Z (reverseWindowMeasure F K) (reverseChain (d:=d) B K) :=
    measurePreserving_pi (fun _ => F.μ) (fun i : Fin K => (B i.val).rowMeasure)
      (fun i => ⟨(B i.val).path_meas,rfl⟩)
  have mk : m ≤ K := le_of_not_gt (fun h => (reverseClock_strictAnti s h).not_ge (cover.trans cut))
  have a : d K = exp l := by simp only [d,max_eq_right mk,reverseLevel,max_eq_left cover]
  have b : d 0 = exp (reverseClock s m) := by simp [d,reverseLevel,max_eq_right cut]
  obtain ⟨Q,T,p,read⟩ := reverse_chain_law (d:=d) B (reverseWindow_Kpos wide cover)
  have path : MeasurePreserving Q.path Q.μ L.rowMeasure :=
    ⟨Q.path_meas,window_row_eq Q L a b⟩
  have eq : reverseAt m ∘ reverseWindowHistory F l s K = Q.path ∘ T ∘ Z := by
    funext w
    ext t
    change reverseWindowHistory F l s K w m t = Q.X t (T (Z w))
    rw [read,reversePrefixRead,reverseWindowHistory,ContinuousMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : m ≤ i.val
    · rw [ite_eq_left h]
      change clipBrownRead F _ _ t (w i) = clipBrownRead F (d (i.val+1)) (d i.val) t (w i)
      rw [show d i.val = reverseLevel l s i.val from congrArg (reverseLevel l s) (max_eq_right h),
        show d (i.val+1) = reverseLevel l s (i.val+1) from
          congrArg (reverseLevel l s) (max_eq_right (h.trans (Nat.le_succ _)))]
    · rw [ite_eq_right h]
      change 0 = clipBrownRead F (d (i.val+1)) (d i.val) t (w i)
      have hh : i.val+1 ≤ m := Nat.lt_of_not_ge h
      rw [clipBrownRead_not_lt F (by simp only [d,max_eq_left hh,
        max_eq_left (Nat.le_of_succ_le hh),lt_self_iff_false,not_false_eq_true])]
  rw [eq]
  exact path.comp (p.comp pres)

#print axioms reverseWindow_suffix
end KiwiLean.R033

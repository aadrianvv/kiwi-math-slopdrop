import KiwiLean.R404.MomentScale

/-! # Mixed count moments as finite pivotal probes -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

def support (r : ℕ) (D : Finset Site) := D.biUnion (sites r)

def prob (t : ℕ) (E : Set Config) (A : Finset Site) :=
  (siteLaw half).real (E ∩ hit A t)

theorem majorant_prob (t : ℕ) (E : Set Config) : majorant t (prob t E) :=
  fun _ => ⟨measureReal_nonneg,measureReal_mono inter_subset_right⟩

theorem pool_count (r n : ℕ) (D : Finset Site) (w : Config) :
    (pool (support r D) n w).card = countCells r n D w := by
  have eq : pool (support r D) n w = D.biUnion (candidates r n w) := by
    ext z
    simp only [pool,support,Finset.mem_filter,Finset.mem_biUnion,candidates]
    aesop
  rw [eq,Finset.card_biUnion]
  · rfl
  exact fun _ _ _ _ ne => candidates_disjoint r n w ne

theorem hit_meas (A : Finset Site) (t : ℕ) : MeasurableSet (hit A t) := by
  have eq : hit A t = ⋂ i ∈ A, {w | physicalArms i t w} := by ext;simp [hit]
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => important_meas i t

theorem pool_int (W : Finset Site) (t k : ℕ) :
    Integrable (fun w => ((pool W t w).card:ℝ)^k) (siteLaw half) := by
  have m : Measurable (fun w => (pool W t w).card) := by
    simp only [pool,Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (important_meas i t) measurable_const measurable_const
  have p := ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp m).pow_const k
  apply Integrable.of_bound p.aestronglyMeasurable ((W.card:ℝ)^k)
  refine Eventually.of_forall fun w => ?_
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_filter_le _ _)) k

theorem expand_integral (W : Finset Site) (t : ℕ) {E : Set Config} (me : MeasurableSet E)
    (k : ℕ) (A : Finset Site) :
    expand W (prob t E) k A =
      ∫ w in E ∩ hit A t, ((pool W t w).card:ℝ)^k ∂siteLaw half := by
  induction k generalizing A with
  | zero => simp [expand,prob]
  | succ k ih =>
    let f := fun w => ((pool W t w).card:ℝ)^k
    let B := fun i => E ∩ hit (insert i A) t
    have bm (i : Site) : MeasurableSet (B i) := me.inter (hit_meas ..)
    have point (w : Config) :
        (∑ i ∈ W, (B i).indicator f w) =
        (E ∩ hit A t).indicator (fun u => ((pool W t u).card:ℝ)^(k+1)) w := by
      have eq (i : Site) : w ∈ B i ↔ w ∈ E ∩ hit A t ∧ physicalArms i t w := by
        simp only [B,mem_inter_iff,hit,mem_ofPred,Finset.forall_mem_insert]
        tauto
      by_cases yes : w ∈ E ∩ hit A t
      · rw [indicator_of_mem yes,pow_succ,mul_comm]
        have sub (i : Site) : (B i).indicator f w =
            (if physicalArms i t w then (1:ℝ) else 0)*f w := by
          simp [Set.indicator,eq,yes]
        simp_rw [sub]
        rw [← Finset.sum_mul,Finset.sum_boole]
        rfl
      rw [indicator_of_notMem yes]
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun m => yes ((eq i).mp m).1) _
    have step (i : Site) : expand W (prob t E) k (insert i A) =
        ∫ w, (B i).indicator f w ∂siteLaw half := by
      rw [ih,integral_indicator (bm i)]
    rw [expand]
    simp_rw [step]
    rw [← integral_finsetSum _ (fun i _ => (pool_int W t k).indicator (bm i)),
      ← integral_indicator (me.inter (hit_meas ..))]
    exact integral_congr_ae (Eventually.of_forall point)

#print axioms expand_integral
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

import KiwiLean.P5a.LaunchEscape

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {u : ℕ} {F : Set Proposal}

/-- Test whether a fresh draw reaches the next skeleton exit.
Ties are included, which only increases our risk estimate. -/
def crash (F : Set Proposal) (R : ℝ) (u : ℕ) (s : State) (p : Proposal) (t : ℝ) :=
  base u s ∧ p ∈ F ∧ ¬ live (evolve R s p t).2.1

def leaps (E : Set Tape) (F : Set Proposal) (R : ℝ) (N u i : ℕ) :=
  E ∩ {ω | crash F R u (path R N i ω) (proposal i ω) (toss i ω)}

def testLeap (F : Set Proposal) (R : ℝ) (u : ℕ) (z : (Bool × State) × Proposal × ℝ) : ℝ :=
  if z.1.1 = true ∧ crash F R u z.1.2 z.2.1 z.2.2 then 1 else 0

def flag (E : Set Tape) (R : ℝ) (N i : ℕ) (ω : Tape) : Bool × State :=
  (if ω ∈ E then true else false,path R N i ω)

def fixedFee (π : Measure Proposal) (E : Set Tape) (F : Set Proposal)
    (R : ℝ) (N u i : ℕ) (p : Proposal) :=
  ∫ ω, ∫ t, testLeap F R u (flag E R N i ω,p,t) ∂unitLaw ∂source π

theorem crash_meas {α : Type*} [MeasurableSpace α] {S : α → State}
    {P : α → Proposal} {T : α → ℝ} (hF : MeasurableSet F)
    (hS : Measurable S) (hP : Measurable P) (hT : Measurable T) (R : ℝ) (u : ℕ) :
    MeasurableSet {x | crash F R u (S x) (P x) (T x)} :=
  ((measurableSet_eq_fun (remain_meas.comp hS) measurable_const).inter
    (measurable_live hS.fst).compl).inter ((hF.preimage hP).inter
    (measurable_live (measurable_evolve (R := R) hS hP hT).snd.fst).compl)

theorem leaps_early (hE : Early i E) (hF : MeasurableSet F) (R : ℝ) (N u : ℕ) :
    Early (i+1) (leaps E F R N u i) := by
  refine ⟨hE.1.inter (crash_meas hF (path_meas R N i) (proposal_meas i) (toss_meas i) R u),?_⟩
  intro x y he
  have hh : ∀ n < i, x n = y n := fun n hn => he n (by omega)
  simp only [leaps,mem_inter_iff,mem_ofPred_eq,hE.2 x y hh,path_prefix R N i x y hh,
    proposal,toss,he i (by omega)]

theorem leaps_boundary (h : ω ∈ leaps E F R N u i) : boundary (path R N (i+1) ω) u := by
  have hb := h.2.1.1
  have ha : active (path R N i ω) := by
    by_cases hh : live (path R N i ω).2.1
    · exact Or.inl hh
    · rw [remain,ite_eq_right hh] at hb
      exact Or.inr (by omega)
  refine ⟨h.2.2.2,?_⟩
  rw [path,(width_next (path_width _ _ _ _) ha _ _).1]
  exact Nat.succ.inj ((left_remain ha).symm.trans hb)

theorem testLeap_meas (hF : MeasurableSet F) (R : ℝ) (u : ℕ) :
    Measurable (testLeap F R u) :=
  Measurable.ite ((measurableSet_eq_fun measurable_fst.fst measurable_const).inter
    (crash_meas hF measurable_fst.snd measurable_snd.fst measurable_snd.snd R u))
    measurable_const measurable_const

theorem testLeap_bound (F : Set Proposal) (R : ℝ) (u : ℕ) (z) :
    ‖testLeap F R u z‖ ≤ 1 := by unfold testLeap; split <;> simp

theorem flag_meas (hE : MeasurableSet E) (R : ℝ) (N i : ℕ) :
    Measurable (flag E R N i) :=
  (Measurable.ite hE measurable_const measurable_const).prodMk (path_meas R N i)

/-- Fresh-pair disintegration is exact for every prefix. -/
theorem leap_integral (π : Measure Proposal) [IsProbabilityMeasure π] (R : ℝ) (N u : ℕ)
    (hE : Early i E) (hF : MeasurableSet F) :
    Integrable (fixedFee π E F R N u i) π ∧
    (source π).real (leaps E F R N u i) = ∫ p, fixedFee π E F R N u i p ∂π := by
  let Y := flag E R N i
  have hy : Measurable Y := flag_meas hE.1 R N i
  have he (x y : Tape) (h : ∀ n < i, x n = y n) : Y x = Y y := by
    simp only [Y,flag,hE.2 x y h,path_prefix R N i x y h]
  let g (ω : Tape) (p : Proposal) := ∫ t, testLeap F R u (Y ω,p,t) ∂unitLaw
  have hg : Measurable (Function.uncurry g) := by
    have hm : Measurable (fun z : (Tape × Proposal) × ℝ =>
        testLeap F R u (Y z.1.1,z.1.2,z.2)) :=
      (testLeap_meas hF R u).comp ((hy.comp measurable_fst.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hi : Integrable (Function.uncurry g) ((source π).prod π) := by
    refine (integrable_const 1).mono' hg.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (norm_integral_le_of_norm_le_const (μ := unitLaw)
      (ae_of_all _ fun _ => testLeap_bound F R u _)).trans_eq (by simp)
  refine ⟨hi.integral_prod_right,?_⟩
  have ht (ω : Tape) : (leaps E F R N u i).indicator (1 : Tape → ℝ) ω =
      testLeap F R u (Y ω,ω i) := by
    by_cases h : ω ∈ E <;> simp [Y,flag,h,testLeap,leaps,proposal,toss,indicator]
  rw [← integral_indicator_one (leaps_early hE hF R N u).1]
  simp_rw [ht]
  rw [slot_average i hy he (testLeap_meas hF R u) (testLeap_bound F R u)]
  exact integral_integral_swap hi

theorem leap_price (hr : 1 ≤ R) (hp : live p) (hw : width R s) (hu : base u s) (hF : p ∈ F) :
    (∫ t, testLeap F R u ((true,s),p,t) ∂unitLaw) ≤
      due R u false s p + due R u true s p := by
  have ha : active s := by
    by_cases hh : live s.2.1
    · exact Or.inl hh
    · have he := hu.1
      rw [remain,ite_eq_right hh] at he
      exact Or.inr (by omega)
  refine le_trans (le_of_eq ?_) (due_exit hr hp hw hu)
  exact integral_congr_ae (ae_of_all _ fun t => by
    by_cases h : live (move (sk R s) (roll p (sk R s) t)) <;>
      simp [testLeap,crash,hu,hF,evolve,ha,after,obs,hu.2,escape,indicator,h])

end
end KiwiLean.P5a.Crossing.Dual.Launch
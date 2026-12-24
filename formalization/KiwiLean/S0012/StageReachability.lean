import KiwiLean.S0012.CensoredKernel
import KiwiLean.S0012.EntropySummation

/-! Factorization of each finite censored-stage survival probability at the
actually selected marker, using its untouched descendant forest. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

namespace Schedule
variable (s : Schedule)

def finiteStageMass (J : ℕ→ℕ) : ℕ→ℕ→Tree→ℝ≥0∞
  | 0,_,_=>1
  | k+1,n,T=>∑' v,s.stageKernel J n v T*finiteStageMass J k (n+1) (below T v)

theorem measurable_finiteStageMass (J : ℕ→ℕ) (k n : ℕ) : Measurable (s.finiteStageMass J k n) := by
  induction k generalizing n with
  | zero=>exact measurable_const
  | succ k ih=> exact Measurable.tsum (fun v=>(s.measurable_stageKernel J n v).mul ((ih (n+1)).comp (measurable_below v)))

theorem finiteStageMass_le_one (J : ℕ→ℕ) (k n : ℕ) (hJ : ∀ j,n≤j→0<J j) (T : Tree) : s.finiteStageMass J k n T≤1 := by
  induction k generalizing n T with
  | zero=>rfl
  | succ k ih=>
    change (∑' v,_*_)≤_
    calc
      _ ≤ ∑' v,s.stageKernel J n v T*1 := ENNReal.tsum_le_tsum (fun v=>mul_le_mul_right (ih _ (fun j hj=>hJ _ (by omega)) _) _)
      _ ≤ _ := by simp only [mul_one,s.stageKernel_mass J n (hJ _ le_rfl) T];split <;> simp

theorem finiteStageMass_anti (J : ℕ→ℕ) (k n : ℕ) (hJ : ∀ j,n≤j→0<J j) (T : Tree) :
    s.finiteStageMass J (k+1) n T≤s.finiteStageMass J k n T := by
  induction k generalizing n T with
  | zero=>exact s.finiteStageMass_le_one J 1 n hJ T
  | succ k ih=>exact ENNReal.tsum_le_tsum (fun v=>mul_le_mul_right (ih (n+1) (fun j hj=>hJ j (by omega)) (below T v)) _)

def stageProb (ν : Measure ℕ) [IsProbabilityMeasure ν] (J : ℕ→ℕ) (n : ℕ) :=
  atStar ν (s.marker n) (fun T => if s.stageOK J n T then (1:ℝ≥0∞) else 0)

theorem stageProb_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (J : ℕ→ℕ) (n : ℕ) : s.stageProb ν J n≤1 := by
  unfold stageProb atStar
  exact (lintegral_mono (g:=fun _ => (1:ℝ≥0∞)) (fun X=>by by_cases h : s.stageOK J n (starRoot (s.marker n) X) <;> simp [h])).trans_eq (by simp)

theorem stageProb_complement (ν : Measure ℕ) [IsProbabilityMeasure ν] (J : ℕ→ℕ) (n : ℕ) :
    s.stageProb ν J n+Measure.infinitePi (fun _ : ℕ=>gw ν) {X | (s.censoredCandidates n (starRoot (s.marker n) X)).card < J n}=1 := by
  let E: Set (ℕ→Tree):={X| J n ≤(s.censoredCandidates n (starRoot (s.marker n) X)).card}
  have hm : MeasurableSet E := measurableSet_le measurable_const
    ((measurable_of_countable (fun A : Finset ℕ=>A.card)).comp ((s.measurable_censoredCandidates n).comp (measurable_starRoot _)))
  have he : s.stageProb ν J n = Measure.infinitePi (fun _ : ℕ=>gw ν) E := by
    rw [←lintegral_indicator_one hm];unfold stageProb atStar
    apply lintegral_congr_ae; filter_upwards with X
    by_cases h : X∈E
    · have hstage : s.stageOK J n (starRoot (s.marker n) X):=⟨rfl,h⟩
      simp [hstage,Set.indicator_of_mem h]
    · have hstage : ¬s.stageOK J n (starRoot (s.marker n) X):=fun ht=>h ht.2
      simp [hstage,Set.indicator_of_notMem h]
  have hc : {X | (s.censoredCandidates n (starRoot (s.marker n) X)).card < J n}=Eᶜ := by ext X;simp [E]
  rw [he,hc,measure_add_measure_compl hm,measure_univ]

theorem finiteStageProduct (ν : Measure ℕ) [IsProbabilityMeasure ν] (J : ℕ→ℕ) (k n : ℕ)
    (hJ : ∀ j,n≤j→0<J j) (hν : ∀ j,n≤j→ν {s.marker j}≠0)
    (hd : ∀ j,s.cap j<s.marker j) (hc : ∀ j r : ℕ, j < r → r < s.far j → s.cap r < s.marker j) :
    atStar ν (s.marker n) (s.finiteStageMass J k n) = ∏ i∈Finset.range k,s.stageProb ν J (n+i) := by
  induction k generalizing n with
  | zero=>simp [atStar,finiteStageMass]
  | succ k ih=>
    rw [show s.finiteStageMass J (k+1) n = (fun T =>∑' v,s.stageKernel J n v T*s.finiteStageMass J k (n+1) (below T v)) from rfl,
      s.stageKernel_fresh ν J n (hν _ le_rfl) (hd _) (hc _) (s.measurable_finiteStageMass J k (n+1)),
      ih (n+1) (fun j hj=>hJ j (by omega)) (fun j hj=>hν j (by omega))]
    simp_rw [s.stageKernel_mass J n (hJ _ le_rfl)]
    rw [Finset.prod_range_succ']
    simp only [stageProb,Nat.add_zero,Nat.add_succ,Nat.succ_add,mul_comm]

end Schedule

theorem actual_stageProb_deficit {n : ℕ} (h : 0<expectedChildren n) :
    1-(polynomialSchedule.stageProb offspring minimumChildren n).toReal ≤4/expectedChildren n := by
  let p:=polynomialSchedule.stageProb offspring minimumChildren n
  let bad:=Measure.infinitePi (fun _ : ℕ=>gw offspring)
    {X | (starChildren (polynomialSchedule.capEligible (n+1)) (markerDegree n) X).card < minimumChildren n}
  have H : p+bad=1 := polynomialSchedule.stageProb_complement offspring minimumChildren n
  have hp : p≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (polynomialSchedule.stageProb_le_one offspring _ _)
  have hbad : bad≠∞ := measure_ne_top _ _
  have HE:= congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add hp hbad,ENNReal.toReal_one] at HE
  have H1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (actual_star_failure n h)
  rw [ENNReal.toReal_ofReal (div_nonneg (by norm_num) h.le)] at H1
  change _≤4/expectedChildren n;linarith

theorem product_deficit_le (f : ℕ→ℝ) (h0 : ∀ n,0≤f n) (h1 : ∀ n,f n≤1) (k : ℕ) :
    1-∏ i∈Finset.range k,f i≤∑ i∈Finset.range k,(1-f i) := by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Finset.prod_range_succ,Finset.sum_range_succ]
    have hP : (∏ i∈Finset.range k,f i)≤1 := Finset.prod_le_one₀ (fun i _=>h0 i) (fun i _=>h1 i)
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr (h1 k))]

theorem eventual_positive_stage_survival : ∀ᶠ n in atTop, ∀ k : ℕ,
    (3/4:ℝ) ≤ (atStar offspring (markerDegree n) (polynomialSchedule.finiteStageMass minimumChildren k n)).toReal := by
  have htail := tendsto_sum_nat_add (fun j : ℕ=>4/expectedChildren j)
  have H : ∀ᶠ n : ℕ in atTop,(∑' i : ℕ,4/expectedChildren (n+i))<1/4 := by
    simpa only [Nat.add_comm] using htail.eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  have hpos : ∀ᶠ n in atTop,0<expectedChildren n := expected_exponential.mono (fun n h=>lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ)<2) n) h)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hpos.and floor_star_large)
  filter_upwards [H,eventually_ge_atTop N] with n hn hNn
  intro k
  have he:=polynomialSchedule.finiteStageProduct offspring minimumChildren k n
    (fun j hj=>(hN j (hNn.trans hj)).2.2.2)
    (fun j _=>by change offspring {markerDegree j}≠0;rw [marker_atom_mass];exact (ENNReal.ofReal_pos.mpr (markerProb_pos j)).ne')
    polynomial_cap_lt (fun j r h1 h2=>(polynomial_censor_bounds j r h1 h2).2.1)
  change atStar offspring (markerDegree n) (polynomialSchedule.finiteStageMass minimumChildren k n)=_ at he
  rw [he,ENNReal.toReal_prod]
  let f:=fun i=> (polynomialSchedule.stageProb offspring minimumChildren (n+i)).toReal
  have h1 (i) : f i≤1 := by simpa [f] using ENNReal.toReal_mono ENNReal.one_ne_top (polynomialSchedule.stageProb_le_one offspring minimumChildren (n+i))
  have hs:=product_deficit_le f (fun _=>ENNReal.toReal_nonneg) h1 k
  have S : Summable (fun i : ℕ=>4/expectedChildren (n+i)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr summable_star_loss
  have hh : (∑ i∈Finset.range k,(1-f i))≤ ∑' i : ℕ,4/expectedChildren (n+i) := by
    apply le_trans (Finset.sum_le_sum (fun i _=>actual_stageProb_deficit (hN (n+i) (by omega)).1))
    exact S.sum_le_tsum _ (fun i _=>div_nonneg (by norm_num) (hN (n+i) (by omega)).1.le)
  linarith

#print axioms Schedule.finiteStageProduct
#print axioms eventual_positive_stage_survival
end
end KiwiLean.S0012

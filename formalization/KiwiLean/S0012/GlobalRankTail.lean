import KiwiLean.S0012.RelativeRate
import KiwiLean.S0012.GenerationTests
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! No chosen-branch independence is used for ranks beyond the cutoff.
Exclude far visibility simultaneously at every legal vertex in a polynomial
ball. Its annealed cost beats even the small mass of the starting marker. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def levelHit (d : ℕ) (E : Set Tree) : Set Tree := {T | ∃ v∈level T d,below T v∈E}

theorem measurableSet_levelHit (d : ℕ) {E : Set Tree} (hE : MeasurableSet E) : MeasurableSet (levelHit d E) := by
  simp only [levelHit,ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion (fun v=>(measurableSet_level_mem d v).inter ((measurable_below v) hE))

theorem levelHit_bound (ν : Measure ℕ) [IsProbabilityMeasure ν] (d : ℕ) {E : Set Tree} (hE : MeasurableSet E) :
    gw ν (levelHit d E)≤(offspringMean ν)^d*gw ν E := by
  let f : Tree→ℝ≥0∞ := E.indicator 1
  have hf : Measurable f := measurable_const.indicator hE
  have H (T : Tree) : (levelHit d E).indicator (1:Tree→ℝ≥0∞) T≤generationTest T d f := by
    by_cases h : T∈levelHit d E
    · obtain ⟨v,hv,he⟩:=h
      rw [Set.indicator_of_mem (show T∈levelHit d E from ⟨v,hv,he⟩)]
      apply le_trans _ (Finset.single_le_sum (f:=fun a=>f (below T a)) (fun _ _=>bot_le) hv)
      simp [f,he]
    · simp [Set.indicator_of_notMem h]
  rw [←lintegral_indicator_one (measurableSet_levelHit d hE)]
  exact (lintegral_mono H).trans_eq ((generationTest_expected ν d hf).trans (by rw [show (∫⁻ T,f T ∂gw ν)=gw ν E from lintegral_indicator_one hE]))

def farSeen (n : ℕ) : Set Tree := ⋃ k : ℕ,{T : Tree | nearMarker (markerDegree (n^4+k)) (entropyDepth (n^4+k)) T}

theorem measurableSet_farSeen (n : ℕ) : MeasurableSet (farSeen n) := MeasurableSet.iUnion (fun _=>measurableSet_nearMarker _ _)

theorem farSeen_prob (n : ℕ) : gw offspring (farSeen n) ≤ ENNReal.ofReal (3*(1/2:ℝ)^(n^4)) := by
  let x:=n^4
  have H (j : ℕ) : gw offspring {T|nearMarker (markerDegree j) (entropyDepth j) T}≤ENNReal.ofReal (3*weight j) := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top (gw offspring) {T|nearMarker (markerDegree j) (entropyDepth j) T})]
    exact ENNReal.ofReal_le_ofReal (nearMarker_real_cost j)
  apply (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun k=>H (x+k))).trans ?_)
  have he (k : ℕ) : weight (x+k)=(1/2:ℝ)^x*weight k := by
    rw [weight,weight,←pow_add];congr 1;omega
  have hsum : HasSum (fun k=>3*weight (x+k)) (3*((1/2:ℝ)^x)*(1/2)) := by
    simpa only [he,←mul_assoc] using weight_hasSum.mul_left (3*((1/2:ℝ)^x))
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>mul_nonneg (by norm_num) (weight_pos _).le) hsum.summable,hsum.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) x])

def farRadius (n : ℕ) := (n+4)^3
def ballFar (n : ℕ) : Set Tree := ⋃ d∈Finset.range (farRadius n+1),levelHit d (farSeen n)
def everyBallClean (s : ℕ) : Set Tree := (⋃ k : ℕ,ballFar (s+k))ᶜ

theorem measurableSet_ballFar (n : ℕ) : MeasurableSet (ballFar n) :=
  MeasurableSet.iUnion fun d=>MeasurableSet.iUnion fun _=>measurableSet_levelHit d (measurableSet_farSeen n)

theorem ballFar_prob (n : ℕ) : gw offspring (ballFar n)≤ENNReal.ofReal (2*baseMean^(farRadius n)*(3*(1/2:ℝ)^(n^4))) := by
  let r:=farRadius n
  let a:=3*(1/2:ℝ)^(n^4)
  have ha : 0≤a := by dsimp [a]; positivity
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ d∈Finset.range (r+1),(ENNReal.ofReal baseMean)^d*ENNReal.ofReal a := by
      apply Finset.sum_le_sum;intro d _
      have h:=levelHit_bound offspring d (measurableSet_farSeen n)
      rw [offspringMean_actual] at h
      exact h.trans (mul_le_mul_right (farSeen_prob n) _)
    _ = ENNReal.ofReal ((∑ d∈Finset.range (r+1),baseMean^d)*a) := by
      rw [←Finset.sum_mul,←ENNReal.ofReal_mul (Finset.sum_nonneg (fun i _=>pow_nonneg baseMean_pos.le i)),
        ENNReal.ofReal_sum_of_nonneg (fun i _=>pow_nonneg baseMean_pos.le i)]
      simp only [ENNReal.ofReal_pow baseMean_pos.le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (at_depth_cost r) ha)

theorem farRadius_exponent {n : ℕ} (hn : 100≤n) : n^3+2*farRadius n ≤ n^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold farRadius
  ring_nf;omega

theorem ballFar_cubic {n : ℕ} (hn : 100≤n) : gw offspring (ballFar n)≤ENNReal.ofReal (6*(1/2:ℝ)^(n^3)) := by
  apply (ballFar_prob n).trans (ENNReal.ofReal_le_ofReal ?_)
  let r:=farRadius n
  have h : baseMean^r≤(2:ℝ)^(2*r) := by
    rw [pow_mul];exact pow_le_pow_left₀ baseMean_pos.le (by norm_num [baseMean]) _
  have hx : (1/2:ℝ)^(n^4)≤(1/2:ℝ)^(n^3+2*r) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (farRadius_exponent hn)
  have hh : (2:ℝ)^(2*r)*(1/2:ℝ)^(2*r)=1 := by rw [←mul_pow];norm_num
  rw [pow_add] at hx
  calc
    _ ≤ 2*((2:ℝ)^(2*r))*(3*((1/2:ℝ)^(n^3)*(1/2:ℝ)^(2*r))) := by gcongr
    _ = _ := by linear_combination 6*(1/2:ℝ)^(n^3)*hh

theorem start_bad_budget {s : ℕ} (hs : 100≤s) :
    gw offspring (everyBallClean s)ᶜ≤ENNReal.ofReal (12*(1/2:ℝ)^(s^3)) := by
  rw [everyBallClean,compl_compl]
  have hpow (k : ℕ) : (1/2:ℝ)^((s+k)^3)≤(1/2:ℝ)^(s^3+k) := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    calc
      s^3+k ≤ s^3+k^3 := Nat.add_le_add_left (Nat.le_self_pow (by decide : 3≠0) k) _
      _ ≤ (s+k)^3 := by ring_nf;omega
  have he (k : ℕ) : 6*(1/2:ℝ)^(s^3+k)=(6*(1/2:ℝ)^(s^3))*(1/2:ℝ)^k := by rw [pow_add];ring
  have hsum := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left (6*(1/2:ℝ)^(s^3))
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' k : ℕ,ENNReal.ofReal (6*(1/2:ℝ)^(s^3+k)) := by
      apply ENNReal.tsum_le_tsum;intro k
      exact (ballFar_cubic (by omega : 100≤s+k)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpow k) (by norm_num)))
    _ = _ := by
      simp only [he]
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hsum.summable,hsum.tsum_eq]
      norm_num;ring

theorem good_mass_start {s : ℕ} (hs : 100≤s) : gw offspring (everyBallClean s)ᶜ < offspring {markerDegree s}/4 := by
  apply lt_of_le_of_lt (start_bad_budget hs)
  rw [marker_atom_mass,←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
  apply (ENNReal.ofReal_lt_ofReal_iff (div_pos (markerProb_pos s) (by norm_num))).mpr
  have hD : 0<(markerDegree s:ℝ)-2 := by
    apply sub_pos.mpr
    exact_mod_cast (show 2<markerDegree s from by have := markerDegree_ge s;omega)
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  unfold markerProb
  apply (lt_div_iff₀ hD).mpr
  have h : (s+2)^2+(s+2)+6 ≤ s^3 := by obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hs;ring_nf;omega
  have hp := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) h
  have he : (markerDegree s:ℝ)*(1/2:ℝ)^((s+2)^2)=1 := by
    simp only [markerDegree,Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
    norm_num
  rw [pow_add,pow_add] at hp
  change _ ≤ (1/2:ℝ)^((s+2)^2)*weight s*(1/2:ℝ)^6 at hp
  calc
    _ ≤ 48*(1/2:ℝ)^(s^3)*(markerDegree s:ℝ) := by
      nlinarith [pow_nonneg (by norm_num : 0≤(1/2:ℝ)) (s^3)]
    _ ≤ 48*((1/2:ℝ)^((s+2)^2)*weight s*(1/2:ℝ)^6)*(markerDegree s:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (Nat.cast_nonneg _)
    _ = (3/4:ℝ)*weight s := by linear_combination (3/4:ℝ)*weight s*he
    _ < weight s := by linarith [weight_pos s]

#print axioms start_bad_budget
#print axioms good_mass_start
end
end KiwiLean.S0012

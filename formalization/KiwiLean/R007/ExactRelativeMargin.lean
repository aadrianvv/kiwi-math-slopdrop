import KiwiLean.R007.ExactRandomBump
/-! An original all-cut probability is stable, relatively, under a
growing linear margin whenever the late wing occupation has ordinary
concentration. The bound is nonasymptotic and tracks the initial
threshold, the side, and the width of the exceptional ordinary tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Bump
open MeasureTheory ProbabilityTheory Finset Set Real BlockFourier
open scoped ENNReal NNReal Classical

def margin {d : ℕ} (b : ℕ→ℝ) (s : ℕ) : Set (ArrayPair d) := {v |
  ∀ k≤d,b k+(s:ℝ)*k ≤ 2*((cappedMass k v.2:ℝ)-cappedMass k v.1)}

theorem gain {d : ℕ} (b : ℕ→ℝ) (s : ℕ) (j : Fin d) (late : d≤2*(j.val+1))
    (v : ArrayPair d) (hv : v∈margin b s) : bumpFavorable j v∈margin b (s+1) := by
  intro k hk
  have H := hv k hk
  have z : k ≤ 2*min k (j.val+1) := by
    rcases le_total k (j.val+1) with a|a
    · rw [min_eq_left a];omega
    · rw [min_eq_right a];omega
  have Z : (k:ℝ) ≤ 2*(min k (j.val+1):ℕ) := by exact_mod_cast z
  change _ ≤ 2*((cappedMass k (bumpFavorable j v).2:ℝ)-cappedMass k v.1)
  rw [bump_mass,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  nlinarith only [H,Z]

theorem occ_bump {d : ℕ} (J : Finset (Fin d)) (j : Fin d) (v : ArrayPair d) :
    count J (bumpFavorable j v).2 ≤ count J v.2+1 := by
  have E (i:Fin d) : occupied ((bumpFavorable j v).2 i) ≤ occupied (v.2 i)+(if i=j then 1 else 0) := by
    by_cases h : i=j
    · rw [ite_eq_left h];linarith only [(occupied_bounds ((bumpFavorable j v).2 i)).2,(occupied_bounds (v.2 i)).1]
    · simp [bumpFavorable,bumpWing,h]
  unfold count
  apply (sum_le_sum (fun i _=>E i)).trans
  rw [sum_add_distrib]
  apply add_le_add_right
  by_cases hj : j∈J <;> simp [hj]

theorem shift_price {d : ℕ} (q : Tilt) (J : Finset (Fin d)) (late : ∀j∈J,d≤2*(j.val+1))
    (cen : 0 < center q J) (b : ℕ→ℝ) (s : ℕ) (u : ℝ) (up : 0 ≤ u) :
    (pairLaw q d).real (margin b 0) ≤
      exp (s*((u+s)/center q J)) * (pairLaw q d).real (margin b s) +
        2*exp (-(u^2)/(2*(J.card:ℝ)/4)) := by
  let μ:=pairLaw q d
  let c:=center q J
  let U:=c+u+s
  let F (r:ℕ) := @margin d b r ∩ {v | count J v.2 ≤ c+u+r}
  have mov (r:ℕ) (hr:r<s) (j:Fin d) (hj:j∈J) (v:ArrayPair d) (hv:v∈F r) :
        bumpFavorable j v∈F (r+1) := by
    refine ⟨gain b r j (late j hj) v hv.1,?_⟩
    change count J (bumpFavorable j v).2 ≤ c+u+(r+1:ℕ)
    push_cast
    have V : count J v.2 ≤ c+u+(r:ℝ) := hv.2
    linarith only [occ_bump J j v,V]
  have cap (r:ℕ) (hr:r<s) (v:ArrayPair d) (hv:v∈F (r+1)) : count J v.2 ≤ U := by
    have e:((r+1:ℕ):ℝ)≤s :=by exact_mod_cast hr
    exact hv.2.trans (add_le_add_right e (c+u))
  have hc : 0 < c :=cen
  have hu : 0 ≤ U := by unfold U;positivity
  have P := iterated_mass q J s F U hu mov cap
  have P' : μ.real (F 0) ≤ (U/c)^s * μ.real (margin b s) := by
    have D : μ.real (F 0) ≤ U^s*(pairLaw q d).real (F s)/c^s := (le_div_iff₀ (pow_pos hc s)).mpr (by simpa only [mul_comm (μ.real (F 0))] using P)
    have R : U^s*(pairLaw q d).real (F s)/c^s=(U/c)^s*μ.real (F s) :=by rw [div_pow];ring
    apply (D.trans_eq R).trans
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (pow_nonneg (div_nonneg hu hc.le) _)
  have e : (U/c)^s ≤ exp (s*((u+s)/c)) := by
    rw [exp_nat_mul]
    apply pow_le_pow_left₀ (div_nonneg hu hc.le)
    rw [show U/c=(u+s)/c+1 by unfold U;field_simp;ring]
    exact add_one_le_exp _
  let T:= {v:ArrayPair d | u ≤ |count J v.2-c|}
  have contain : @margin d b 0 ⊆ F 0∪T := by
    intro v hv
    by_cases h : count J v.2 ≤ c+u
    · exact Or.inl ⟨hv,by change count J v.2 ≤ c+u+(0:ℕ);simpa using h⟩
    · exact Or.inr ((by linarith : u ≤ count J v.2-c).trans (le_abs_self _))
  have pf : MeasurePreserving (Prod.snd : ArrayPair d→Fin d→ℕ) μ (wingLaw q d) :=
    measurePreserving_snd
  have pt := pf.measure_preimage ((Set.to_countable {x:Fin d→ℕ | u≤|count J x-c|}).measurableSet.nullMeasurableSet)
  have pt' : μ.real T ≤ 2*exp (-(u^2)/(2*(J.card:ℝ)/4)) :=
    (congrArg ENNReal.toReal pt).trans_le (wing_count_tail q J u up)
  exact ((measureReal_mono (μ:=μ) contain).trans (measureReal_union_le _ _)).trans
    (add_le_add (P'.trans (mul_le_mul_of_nonneg_right e measureReal_nonneg)) pt')

#print axioms shift_price
end KiwiLean.R007.Switch.Bump


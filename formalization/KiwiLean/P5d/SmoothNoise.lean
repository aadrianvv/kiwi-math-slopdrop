import KiwiLean.P5d.GainErrors
import KiwiLean.P5d.GaussianExcursion
import KiwiLean.P5d.PacketPair
import KiwiLean.P5d.RawPosition

/-! No strong approximation is assumed. The only path perturbation
is the explicitly added independent Gaussian row. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.P5d.Haar
open scoped NNReal
noncomputable section

variable {d k : ℕ} {G : ProbabilityMeasure (VectorD d)}

def loud (d k : ℕ) : Set (Coeff k d) :=
  ⋃ i, ⋃ r, {z | (k:ℝ)^2 ≤ |z i r|}

theorem loud_measurable (d k : ℕ) : MeasurableSet (loud d k) :=
  MeasurableSet.iUnion (fun i ↦ MeasurableSet.iUnion (fun r ↦
    measurableSet_le measurable_const (((measurable_pi_apply r).comp
      (measurable_pi_apply i)).abs)))

theorem loud_small (hg : CenteredLaw (G : Measure (VectorD d))) :
    ∀ᶠ k : ℕ in atTop, (rowLaw G k : Measure (Coeff k d)).real (loud d k) * (2:ℝ)^k ≤ 1 := by
  let L (r : Fin d) : VectorD d →L[ℝ] ℝ := ContinuousLinearMap.proj r
  choose v hv using fun r ↦ hg (L r)
  let V := ∑ r, (v r : ℝ)
  filter_upwards [Gain.errors 0 V d,eventually_ge_atTop 6] with k hb hk
  let μ := (rowLaw G k : Measure (Coeff k d))
  let E (i : Idx k) (r : Fin d) := {z : Coeff k d | (k:ℝ)^2 ≤ |z i r|}
  have hh (i : Idx k) (r : Fin d) : μ.real (E i r) ≤ 2*exp (V/2-6*k) := by
    have hu : HasLaw (Function.eval i) (G : Measure (VectorD d)) μ :=
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Idx k ↦ (G : Measure (VectorD d))) i).map_eq⟩
    have hw : HasLaw (L r) (gaussianReal 0 (v r)) (G : Measure (VectorD d)) :=
      ⟨(L r).continuous.measurable.aemeasurable,hv r⟩
    refine (gaussian_abs_tail (hw.comp hu) ((k:ℝ)^2)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    have hr : (v r : ℝ) ≤ V := single_le_sum (f := fun s ↦ (v s : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ r)
    have hk' : 6 ≤ (k:ℝ) := by exact_mod_cast hk
    nlinarith only [hr,hk']
  have hi (i : Idx k) : μ.real (⋃ r, E i r) ≤ d * (2*exp (V/2-6*k)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have ht := sum_le_sum (s := (univ : Finset (Fin d))) (fun r _ ↦ hh i r)
    rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have he : μ.real (loud d k) ≤ (2:ℝ)^k * (d * (2*exp (V/2-6*k))) := by
    unfold loud
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have ht := sum_le_sum (s := (univ : Finset (Idx k))) (fun i _ ↦ hi i)
    rwa [sum_const,card_univ,show Fintype.card (Idx k) = 2^k from Fintype.card_fin _,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
  have hn : 0 ≤ μ.real (loud d k) := measureReal_nonneg
  have hh' := (hb _ 0 hn he (by simp)).1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hh'
  linarith only [hn,show 0 ≤ (2:ℝ)^k*(1/2:ℝ)^(4*k) by positivity]

def noisy (x z : Coeff k d) := raw d k x + (k:ℝ)^20 • z

theorem quiet_positions (hk : 0 < k) {z : Coeff k d} (hz : z ∉ loud d k)
    (x : Coeff k d) {i : ℕ} (hi : i < 2^k) (r : Fin d) :
    |position (noisy x z) i r - walk (extendWord x) i r| ≤ 2*(k:ℝ)^24 := by
  have ha (j : Idx k) (c : Fin d) :
      |noisy x z j c - raw d k x j c| ≤ (k:ℝ)^20*(k:ℝ)^2 := by
    have he : |z j c| ≤ (k:ℝ)^2 := le_of_not_ge (fun h ↦
      hz (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨c,h⟩⟩))
    simp only [noisy,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,
      abs_mul,abs_of_nonneg (show 0 ≤ (k:ℝ)^20 by positivity)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  rw [← position_raw]
  refine (position_error (by positivity) _ _ ha hi.le r).trans ?_
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  calc
    _ ≤ (2*(k:ℝ)^2) * ((k:ℝ)^20*(k:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hk']) (by positivity)
    _ = _ := by ring

#print axioms loud_small
#print axioms quiet_positions
end
end KiwiLean.P5d.Hybrid

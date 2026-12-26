import KiwiLean.R007.MiddleBias

/-! # The favorable dyadic block costs a fixed factor independent of its position -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m : ℕ} {M t K : ℝ}

theorem calm_half (hM : 0 < M) (hm : 0 < m) :
    1/2 ≤ (tailWingLaw (boltzTilt M hM) m m).real (calm hM m m allowance) := by
  let μ := tailWingLaw (boltzTilt M hM) m m
  let A := calm hM m m allowance
  have hh : μ.real Aᶜ ≤ 1/2 := by
    apply (calm_price hM m hm allowance_pos).trans
    rw [div_self (by positivity : (m:ℝ) ≠ 0),div_le_iff₀ allowance_pos,allowance]
    linarith [show 0 < prefixMomentConstant 2 by unfold prefixMomentConstant; positivity]
  have hs := measureReal_union_le (μ:=μ) A Aᶜ
  rw [Set.union_compl_self,probReal_univ] at hs
  change _ ≤ μ.real A
  linarith

def fee (K : ℝ) := blockFee K + log 4

theorem favorable_price (hM : 0 < M) (hm : 0 < m) (hm' : (2:ℝ)*m ≤ M)
    (hk : 0 ≤ K) (hc : ceiling K ≤ √(m:ℝ)) :
    exp (-fee K) ≤ (tailPairLaw (boltzTilt M hM) m m).real (favorable M K m) := by
  let t := amplitude K / √(m:ℝ)
  have ha := amplitude_pos hk
  have hs : 0 < √(m:ℝ) := by positivity
  have ht2 : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ hs]
    linarith [(max_le_iff.mp hc).1]
  have hp : 0 < 1-t := by linarith
  have hn : 0 < 1+t := by unfold t; positivity
  let μ := separate hM hp hn m m
  have : IsProbabilityMeasure μ := by unfold μ separate; infer_instance
  let A := calm (div_pos hM hp) m m allowance ×ˢ calm (div_pos hM hn) m m allowance
  have hh : 1/2*(1/2) ≤ μ.real A := by
    unfold A μ separate rate
    rw [measureReal_prod_prod]
    exact mul_le_mul (calm_half _ hm) (calm_half _ hm) (by norm_num) measureReal_nonneg
  apply le_trans (b:=exp (-blockFee K)*μ.real A)
  · apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
    rw [fee,neg_add,exp_add,exp_neg (log _),exp_log (by norm_num)]
    exact le_of_eq (by ring)
  apply atom_compare (exp_pos _).le
  intro v hv
  obtain ⟨hl,hu⟩ := favorable_of_calm hM hm hm' hk hc (t:=t) rfl hp hn v hv.1 hv.2
  refine ⟨hl,?_⟩
  have he := paired_atom hM hp hn m v
  rw [effect_diff] at he
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact he.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) measureReal_nonneg)

#print axioms favorable_price
end KiwiLean.R007.Switch.Low.Middle

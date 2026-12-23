import KiwiLean.S0012.SpineOffsetTilt

/-! Exact finite exponential Markov bound on paths having too few
complement-D visits along a prescribed offset. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def offsetAvoidMass (w : Tree→ℝ) (m : ℝ) (D : Set Tree) (n s j : ℕ) (a : ℝ) (T : Tree) : ℝ≥0∞ :=
  ∑ v∈(level T (s+j*n)).filter (fun v=>(offsetCount D n s j T v:ℝ)≤a*(j:ℝ)),
    spinePathMass w (ENNReal.ofReal m) T v

theorem offsetAvoidMass_bound (w : Tree→ℝ) (m : ℝ) (D : Set Tree)
    (n s j : ℕ) (a t : ℝ) (ht : 0<t) (ht' : t<1) (T : Tree) :
    offsetAvoidMass w m D n s j a T ≤
      ENNReal.ofReal (Real.exp (-Real.log t*a*(j:ℝ)))*
      ∑ v∈level T (s+j*n),spinePathMass w (ENNReal.ofReal m) T v*(ENNReal.ofReal t)^(offsetCount D n s j T v) := by
  let B:=ENNReal.ofReal (Real.exp (-Real.log t*a*(j:ℝ)))
  let b:=ENNReal.ofReal (Real.exp (Real.log t*a*(j:ℝ)))
  have Hb : B*b=1 := by
    unfold B b
    rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
    have e : -Real.log t*a*(j:ℝ)+Real.log t*a*(j:ℝ)=0 := by ring
    rw [e,Real.exp_zero,ENNReal.ofReal_one]
  have H (v : Address) (hv : (offsetCount D n s j T v:ℝ)≤a*(j:ℝ)) :
      b≤(ENNReal.ofReal t)^(offsetCount D n s j T v) := by
    unfold b
    have E : t^(offsetCount D n s j T v)=Real.exp ((offsetCount D n s j T v:ℝ)*Real.log t) := by rw [Real.exp_nat_mul,Real.exp_log ht]
    rw [←ENNReal.ofReal_pow ht.le,E]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [mul_assoc,mul_comm (Real.log t) (a*(j:ℝ))]
    exact mul_le_mul_of_nonpos_right hv (Real.log_neg ht ht').le
  unfold offsetAvoidMass
  calc
    _ ≤ ∑ v∈(level T (s+j*n)).filter (fun v=>(offsetCount D n s j T v:ℝ)≤a*(j:ℝ)),
      B*(spinePathMass w (ENNReal.ofReal m) T v*(ENNReal.ofReal t)^(offsetCount D n s j T v)) := by
      apply Finset.sum_le_sum
      intro v hv
      have hb := H v (Finset.mem_filter.mp hv).2
      calc
        _ = B*(spinePathMass w (ENNReal.ofReal m) T v*b) := by rw [mul_left_comm B, Hb,mul_one]
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right hb _) _
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_right
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>bot_le)

#print axioms offsetAvoidMass_bound
end
end KiwiLean.S0012

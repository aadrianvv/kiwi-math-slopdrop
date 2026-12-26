import KiwiLean.R007.MiddleLaw

/-! # Comparisons under a tilted wing law in physical units -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ} {M t r A : ℝ}

def effect (M : ℝ) (m : ℕ) (x : Fin w → ℕ) (k : ℕ) :=
  ∑ i, cutW k (m+i.val)*(cellSize M (m+i.val)*x i - target (cellSize M (m+i.val)) 1)

def drift (M : ℝ) (m w : ℕ) (r : ℝ) (k : ℕ) :=
  ∑ i : Fin w, cutW k (m+i.val)*(target (cellSize M (m+i.val)) r -
    target (cellSize M (m+i.val)) 1)

theorem effect_total (M : ℝ) (m : ℕ) (x : Fin w → ℕ) :
    effect M m x (m+w) = ∑ i, (cellSize M (m+i.val)*x i - target (cellSize M (m+i.val)) 1) := by
  apply sum_congr rfl
  intro i _
  rw [cutW,min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast
    (show m+i.val+1 ≤ m+w from by omega))),one_mul]

theorem effect_diff (M : ℝ) (m : ℕ) (v : ArrayPair w) :
    (∑ i, cellSize M (m+i.val)*((v.1 i:ℝ)-v.2 i)) =
      effect M m v.1 (m+w) - effect M m v.2 (m+w) := by
  rw [effect_total,effect_total,←sum_sub_distrib]
  apply sum_congr rfl
  intro _ _
  ring

theorem target_id (hM : 0 < M) (hr : 0 < r) (i j : ℕ) :
    cellSize M i * j - target (cellSize M i) r =
      (cellSize (M/r) i * centeredGeo (geomSuccess (rate hM hr) i) j) / r := by
  rw [rate,boltzmann_success_as_exp,centeredGeo,geoMean]
  simp only [expSuccess,sub_sub_cancel]
  have he : cellSize (M/r) i = r*cellSize M i := by unfold cellSize; field_simp
  change _ = (cellSize (M/r) i * ((j:ℝ)-exp (-cellSize (M/r) i) /
    (1-exp (-cellSize (M/r) i)))) / r
  rw [he,target,mul_assoc,mul_div_cancel_left₀ _ hr.ne',mul_sub,←mul_div_assoc]

theorem effect_bound (hM : 0 < M) (hr : 0 < r) (hm : 0 < m) {x : Fin w → ℕ}
    (hx : x ∈ calm (div_pos hM hr) m w A) (k : ℕ) :
    |effect M m x k - drift M m w r k| ≤ factor m k * (A*√(w:ℝ)) / r := by
  have he : effect M m x k - drift M m w r k =
      (∑ i, cutW k (m+i.val)*letters (div_pos hM hr) m x i) / r := by
    rw [effect,drift,←sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro i _
    rw [←mul_sub,sub_sub_sub_cancel_right,target_id hM hr,←mul_div_assoc]
    rfl
  rw [he,abs_div,abs_of_pos hr]
  exact div_le_div_of_nonneg_right ((sum_cut hm _ k).trans
    (mul_le_mul_of_nonneg_left hx (factor_nonneg _ _))) hr.le

theorem calm_effect (hM : 0 < M) (hm : 0 < m) {x : Fin w → ℕ}
    (hx : x ∈ calm hM m w A) (k : ℕ) :
    |effect M m x k| ≤ factor m k * (A*√(w:ℝ)) := by
  have he {T : ℝ} (ht : 0 < T) (h : T = M) : x ∈ calm ht m w A := by subst T; exact hx
  have hh := he (div_pos hM zero_lt_one) (div_one M)
  simpa [drift] using effect_bound hM zero_lt_one hm hh k

theorem scale_small (hm : (2:ℝ)*m ≤ M) (hM : 0 < M) (i : Fin m) :
    0 < cellSize M (m+i.val) ∧ cellSize M (m+i.val) ≤ 1 := by
  unfold cellSize
  refine ⟨by positivity,(div_le_one hM).mpr ?_⟩
  push_cast
  linarith [show (i.val:ℝ)+1 ≤ m by exact_mod_cast i.isLt]

theorem drift_bounds (hM : 0 < M) (hm : 0 < m) (hm' : (2:ℝ)*m ≤ M)
    (ht : 0 ≤ t) (h2 : t ≤ 1/2) (k : ℕ) :
    let a := drift M m m (1-t) k
    let b := -drift M m m (1+t) k
    factor m k * (m*t/32) ≤ b ∧ b ≤ a ∧ a ≤ 16*t*m ∧ a-b ≤ 64*t^2*m := by
  intro a b
  let g (i : Fin m) := cellSize M (m+i.val)
  let f (i : Fin m) := cutW k (m+i.val)
  have hc (i : Fin m) : 0 ≤ f i := by unfold f cutW; positivity
  have hu (i : Fin m) : f i ≤ 1 := min_le_left ..
  let P (i : Fin m) := target (g i) (1-t) - target (g i) 1
  let Q (i : Fin m) := target (g i) 1 - target (g i) (1+t)
  have hi (i : Fin m) := drifts (scale_small hm' hM i).1 (scale_small hm' hM i).2 ht h2
  have ea : a = ∑ i, f i*P i := rfl
  have eb : b = ∑ i, f i*Q i := by
    simp only [b,drift,←sum_neg_distrib,←mul_neg,neg_sub]
    rfl
  rw [ea,eb,←sum_sub_distrib]
  refine ⟨?_,sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i).2.1 (hc i)),?_,?_⟩
  · have hh (i : Fin m) : factor m k / 2 * (t/16) ≤ f i*Q i :=
      mul_le_mul (lower_cut hm k i) (hi i).1 (by positivity) (hc i)
    apply le_trans _ (sum_le_sum (s:=univ) (fun i _ => hh i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · apply (sum_le_sum (s:=univ) (fun i _ =>
      (mul_le_mul_of_nonneg_left (hi i).2.2.1 (hc i)).trans
        (mul_le_of_le_one_left (by positivity) (hu i)))).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  · have hh (i : Fin m) : f i*P i - f i*Q i ≤ 64*t^2 := by
      rw [←mul_sub]
      exact (mul_le_mul_of_nonneg_left (hi i).2.2.2 (hc i)).trans
        (mul_le_of_le_one_left (by positivity) (hu i))
    apply (sum_le_sum (s:=univ) (fun i _ => hh i)).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

#print axioms drift_bounds
#print axioms effect_bound
end KiwiLean.R007.Switch.Low.Middle

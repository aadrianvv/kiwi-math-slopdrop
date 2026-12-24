import KiwiLean.S0005.CutCounting
import KiwiLean.S0005.CutUnion

/-! S0005. The multiscale trials, with fixed small motion on both
remaining portions of the path up to time three quarters. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Plan
variable (P : Plan)
variable {n : ℕ} {t : ℝ}

abbrev calm := tube 0 0 (1/10)

def trial (W : ℝ → Ω → ℂ) (t : ℝ) (n : ℕ) :=
  (occurs W 0 (t-P.R 0) calm ∩ occurs W (t+P.R 0) (3/4) calm) ∩ P.pile W t 0 n

def tries (W : ℝ → Ω → ℂ) (n : ℕ) := ⋃ i : Fin (P.B^n), P.trial W (P.center i) n

theorem trial_win (W : ℝ → Ω → ℂ) (ht : t ∈ central) (n : ℕ) :
    MeasurableSet[window W 0 (3/4)] (P.trial W t n) := by
  have ha := P.before ht 0
  have hb : t+P.R 0 ≤ 3/4 := by linarith [ht.2,P.R_zero]
  have hc := P.R_pos 0
  have m : MeasurableSet calm := tube_meas ..
  exact ((win_mono W (Icc_subset_Icc le_rfl (by linarith)) _ (occurs_meas ha m)).inter
    (win_mono W (Icc_subset_Icc (by linarith) le_rfl) _ (occurs_meas hb m))).inter
      (win_mono W (Icc_subset_Icc ha hb) _ (P.pile_inner W t 0 n))

theorem tries_win (W : ℝ → Ω → ℂ) (n : ℕ) :
    MeasurableSet[window W 0 (3/4)] (P.tries W n) :=
  MeasurableSet.iUnion (fun i => P.trial_win W (P.center_mem i) n)

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem trial_mass (h : Brownian μ W) (ht : t ∈ central) (n : ℕ) :
    μ.real (P.trial W t n) = mass μ W calm ^ 2 * P.q μ W ^ n := by
  have ha : 0 < t-P.R 0 := by linarith [ht.1,P.R_zero]
  have hb : t+P.R 0 < 3/4 := by linarith [ht.2,P.R_zero]
  have hc := P.R_pos 0
  have m : MeasurableSet calm := tube_meas ..
  have L := occurs_meas (W:=W) ha.le m
  have R := occurs_meas (W:=W) hb.le m
  have hi : t-P.R 0 < t+P.R 0 := by linarith
  have hi' : 0 ≤ t+P.R 0 := ha.le.trans hi.le
  have I := win_sides h le_rfl ha.le hi hb (by norm_num)
  have J := win_indep h le_rfl hi.le hi' hb (by norm_num)
  let V := window W 0 (t-P.R 0) ⊔ window W (t+P.R 0) (3/4)
  have M := ((show window W 0 (t-P.R 0) ≤ V from le_sup_left) _ L).inter
    ((show window W (t+P.R 0) (3/4) ≤ V from le_sup_right) _ R)
  unfold V at M
  clear V
  rw [trial,real_indep I M (P.pile_inner W t 0 n),real_indep J L R,
    P.pile_mass h ht,occurs_mass h le_rfl ha (by linarith) m,
    occurs_mass h hi' hb (by norm_num) m,Nat.sub_zero,sq]

theorem tries_lower (h : Brownian μ W) (g : 1 < P.q μ W * P.B) (n : ℕ) :
    (mass μ W calm ^ 2)^2 / P.spread μ W ≤ μ.real (P.tries W n) := by
  have C : 0 < mass μ W calm := tube_pos h 0 0 (by norm_num)
  have q := P.q_pos g
  have b := P.Bpos
  apply union_lower (D:=(P.B:ℝ)^n * P.q μ W^n)
    (fun i => win_le h _ _ _ (P.trial_win W (P.center_mem i) n))
    (by positivity) (P.spread_pos g) (by positivity)
  · simp only [P.trial_mass h (P.center_mem _) n,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    exact le_of_eq (by ring)
  refine le_trans ?_ (P.second h g n)
  exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
    measureReal_mono (inter_subset_inter inter_subset_right inter_subset_right)))

end Plan
#print axioms Plan.tries_lower
end KiwiLean.S0005.Cut

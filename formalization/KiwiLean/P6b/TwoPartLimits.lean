import KiwiLean.P6b.TwoPartEnvelope
import KiwiLean.P6b.ProfileLimits

/-! The two distinct relative asymptotics for 1/2 < p < 1 and the
unrestricted clique-body maximum. Both windows and both maxima are
explicit functions of the prescribed density and the integer order. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Extremes Spread Filter
open scoped Topology
noncomputable section

def plusScale (H : ℝ → ℝ) (p : ℝ) (n : ℕ) :=
  movingB 1 H p n * Mplus p (displacementCap p) (isolateCap p) n

def minusScale (H : ℝ → ℝ) (p : ℝ) (n : ℕ) :=
  movingB 1 H p n * Mminus p (displacementCap p) (isolateCap p) n

variable {H : ℝ → ℝ} {p ε : ℝ}

theorem two_part_sandwich (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      1-ε ≤ ((fPlus n (1-p):ℝ)/n.factorial)/plusScale H p n ∧
      ((fPlus n (1-p):ℝ)/n.factorial)/plusScale H p n ≤
        Reciprocal.graphMaximum n (cap p n)/plusScale H p n ∧
      Reciprocal.graphMaximum n (cap p n)/plusScale H p n ≤ 1+ε ∧
      1-ε ≤ (fMinus n p:ℝ)*minusScale H p n ∧
      (fMinus n p:ℝ)*minusScale H p n ≤ 1+ε := by
  have hp : 0 < p := lt_trans (by norm_num) hl
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  let θ := 1-1/(1+ε)
  have he : 0 < 1+ε := by positivity
  have hθ : 0 < θ := sub_pos.mpr ((div_lt_one he).mpr (by linarith))
  have hθ' : θ < 1 := sub_lt_self _ (by positivity)
  have hsmall : 1-ε ≤ 1/(1+ε) := by rw [le_div_iff₀ he]; nlinarith [sq_nonneg ε]
  have hθe : 1-θ = 1/(1+ε) := by unfold θ; ring
  filter_upwards [eventually_gt_atTop (0:ℕ),profile_attainment h hp hu,graph_envelope h hl hu hε,
    reciprocal_envelope h hl hu hε,
    maxima_construction h hl hu (displacementCap p) (isolateCap p) hθ hθ',
    movingB_pos H (t := 1) le_rfl hlo hhi,best_lower false hl hu] with n hn ha henv hr hc hB hM
  have hm : 0 < Mplus p (displacementCap p) (isolateCap p) n := (Real.exp_pos _).trans_le hM
  have hS : 0 < plusScale H p n := mul_pos hB hm
  obtain ⟨G,hG,hg⟩ := ha.1
  let _ : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by simpa using hn)
  have htop : Reciprocal.graphMaximum n (cap p n) ≤ (1+ε)*plusScale H p n := by
    rw [← hg,plusScale]
    exact (henv (Fin n) G (Fintype.card_fin n) hG).trans_eq (by ring)
  refine ⟨?_,div_le_div_of_nonneg_right ha.2.1 hS.le,(div_le_iff₀ hS).mpr htop,?_,?_⟩
  · have hh := (le_div_iff₀ hB).mp hc.1
    apply hsmall.trans
    rw [le_div_iff₀ hS,← hθe,plusScale]
    exact le_trans (le_of_eq (by ring)) hh
  · apply hsmall.trans
    rw [div_le_iff₀ he,minusScale]
    exact hr.trans_eq (by ring)
  · have hh := hc.2
    rw [hθe,minusRatio,one_div,mul_assoc,inv_mul_le_iff₀ he, mul_one] at hh
    rw [minusScale]
    exact le_trans (le_of_eq (by ring)) hh

private theorem squeeze_one {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1-ε ≤ f n ∧ f n ≤ 1+ε) :
    Tendsto f atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [h ((1-a)/2) (by linarith)] with n hn
    linarith only [ha,hn.1]
  · intro b hb
    filter_upwards [h ((b-1)/2) (by linarith)] with n hn
    linarith only [hb,hn.2]

theorem two_part_limits (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1) :
    Tendsto (fun n ↦ ((fPlus n (1-p):ℝ)/n.factorial)/plusScale H p n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (fMinus n p:ℝ)*minusScale H p n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ Reciprocal.graphMaximum n (cap p n)/plusScale H p n) atTop (𝓝 1) := by
  have hh := fun {ε : ℝ} (hε : 0 < ε) ↦ two_part_sandwich h hl hu hε
  refine ⟨squeeze_one ?_,squeeze_one ?_,squeeze_one ?_⟩
  · exact fun _ hε ↦ (hh hε).mono fun _ hn ↦ ⟨hn.1,hn.2.1.trans hn.2.2.1⟩
  · exact fun _ hε ↦ (hh hε).mono fun _ hn ↦ hn.2.2.2
  · exact fun _ hε ↦ (hh hε).mono fun _ hn ↦ ⟨hn.1.trans hn.2.1,hn.2.2.1⟩

#print axioms two_part_sandwich
#print axioms two_part_limits
end
end KiwiLean.P6b.TwoPart

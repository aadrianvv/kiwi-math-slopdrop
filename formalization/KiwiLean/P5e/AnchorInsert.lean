import KiwiLean.P5e.AnchorEvents
import KiwiLean.P5e.AnchorPieces
import Mathlib.Tactic.FinCases

/-! Geometry of one successful pair of trials. The early vertical
displacement pays for the later chain's negative initial height.
No assumption on the intermediate path between the two pieces. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart
open scoped NNReal ENNReal
noncomputable section

def GoodSteps (τ : Path → ℝ≥0∞) (x : Path) : Prop :=
  ∀ i c, x (clock τ x i) c + 1 ≤ x (clock τ x (i+1)) c

theorem clock_mono (τ : Path → ℝ≥0∞) (x : Path) : Monotone (clock τ x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [clock_succ]
  exact le_add_of_nonneg_right zero_le

variable {τ : Path → ℝ≥0∞} {x : Path} {k : ℕ} {a b H L D : ℝ}

theorem GoodSteps.mono (h : GoodSteps τ x) (c : Fin 2) :
    Monotone (fun i ↦ x (clock τ x i) c) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (le_add_of_nonneg_right zero_le_one).trans (h i c)

theorem GoodSteps.path (h : GoodSteps τ x) (s k : ℕ) :
    Anchored x (clock τ x s) (clock τ x (s+k)) k := by
  induction k with
  | zero => exact Anchored.refl _ _
  | succ k ih =>
    exact ih.append (Anchored.single (clock_mono τ x (Nat.le_succ (s+k))) (h _))

theorem GoodSteps.base (h : GoodSteps τ x) (hx : x 0 = 0) (k : ℕ) :
    (k:ℝ) ≤ reward (parts τ) (anchoredPay k) 0 x := by
  rw [reward_score τ hx]
  exact Nat.cast_le.mpr (h.path 0 k).le_score

theorem GoodSteps.three (h : GoodSteps τ x) (hx : x 0 = 0) (k : ℕ) :
    reward (parts τ) (anchoredPay k) 0 x + reward (parts τ) (anchoredPay k) k x +
      reward (parts τ) (anchoredPay k) (2*k) x ≤
      reward (parts τ) (anchoredPay (3*k)) 0 x := by
  rw [reward_score τ hx,reward_score τ hx,reward_score τ hx,reward_score τ hx,
    zero_add,zero_add,show 2*k = k+k by omega,show 3*k = k+k+k by omega,
    ← Nat.cast_add,← Nat.cast_add,Nat.cast_le]
  have h₀ := (h.path 0 k).maximal
  rw [zero_add] at h₀
  exact ((h₀.append (h.path k k).maximal).append (h.path (k+k) k).maximal).le_score

theorem GoodSteps.splice (h : GoodSteps τ x) (hx : x 0 = 0)
    {i j m : ℕ} (hij : i < j) (hjm : j < m)
    (hi : parts τ i x ∈ vertical L) (hj : parts τ j x ∈ Embedded H L) :
    4*H ≤ (score x (clock τ x 0) (clock τ x m) : ℝ) := by
  obtain ⟨n,u,hn,hu,ht,h₀,h₁,h₂⟩ := hj
  have g := records_part τ hx i
  have f := records_part τ hx j
  have gt := g.coord _ le_rfl 1
  rw [g.1] at gt
  change L ≤ (parts τ i x).2 (parts τ i x).1 1 at hi
  have hhor : x (clock τ x 0) 0 + 1 ≤ x (clock τ x j) 0 :=
    (h 0 0).trans (h.mono 0 (show 0+1 ≤ j by omega))
  have hver : x (clock τ x 0) 1 + L ≤ x (clock τ x j) 1 := by
    have hmi : x (clock τ x (i+1)) 1 ≤ x (clock τ x j) 1 := h.mono 1 hij
    refine le_trans ?_ hmi
    rw [gt,add_comm]
    exact add_le_add hi (h.mono 1 (Nat.zero_le i))
  have hu₀ := (hu.mono (Nat.zero_le _) le_rfl).trans ht
  have ha : Anchored x (clock τ x j + u 0) (clock τ x j + u n) n :=
    f.lift ⟨u,rfl,rfl,hu⟩ ht
  have hb : Anchored x (clock τ x 0) (clock τ x j + u 0) 1 := by
    refine Anchored.single ((clock_mono τ x (Nat.zero_le _)).trans (le_add_of_nonneg_right zero_le)) ?_
    intro c
    rw [f.coord _ hu₀]
    fin_cases c
    · exact hhor.trans (le_add_of_nonneg_left h₀)
    change x (clock τ x 0) 1 + 1 ≤ (parts τ j x).2 (u 0) 1 + x (clock τ x j) 1
    linarith only [hver,h₁]
  have hc : Anchored x (clock τ x j + u n) (clock τ x m) 1 := by
    have hu' : clock τ x j + u n ≤ clock τ x (j+1) :=
      (add_le_add le_rfl ht).trans_eq f.1
    refine Anchored.single (hu'.trans (clock_mono τ x hjm)) ?_
    intro c
    have hmj : x (clock τ x (j+1)) c ≤ x (clock τ x m) c := h.mono c hjm
    refine le_trans ?_ hmj
    rw [← f.1,f.coord _ le_rfl,f.coord _ ht]
    linarith only [h₂ c]
  have hh := ((hb.append ha).append hc).le_score
  exact hn.trans (Nat.cast_le.mpr (by omega))

theorem GoodSteps.win (h : GoodSteps τ x) (hx : x 0 = 0)
    (hw : x ∈ bonus (parts τ) k (vertical L) (Embedded H L)) :
    4*H ≤ reward (parts τ) (anchoredPay (3*k)) 0 x := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hw
  rw [reward_score τ hx,zero_add]
  exact h.splice hx (i := k+i.val) (j := 2*k+j.val) (by omega) (by omega) hi hj

theorem anchored_step {μ : Measure Path} (P : Pieces μ (parts τ))
    (h : ∀ᵐ x ∂μ, x 0 = 0 ∧ GoodSteps τ x)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hu : a / (k:ℝ) ≤ μ.real (parts τ 0 ⁻¹' vertical L))
    (hv : b / (k:ℝ) ≤ μ.real (parts τ 0 ⁻¹' Embedded H L))
    (hH : 0 < H) (hD : 3 ≤ D) (hD' : D ≤ 4) :
    (3*normalized μ (parts τ) (anchoredPay k) H +
      gain a b * (1-normalized μ (parts τ) (anchoredPay k) H))/D ≤
      normalized μ (parts τ) (anchoredPay (3*k)) (D*H) :=
  P.normalized_step hk ha hb (vertical_meas L) (embedded_meas H L) hu hv
    (anchoredPay_meas k) anchoredPay_nonneg (anchoredPay_meas (3*k)) hH hD hD'
    (h.mono fun _ hx ↦ hx.2.three hx.1 k) (h.mono fun _ hx ↦ hx.2.win hx.1)

#print axioms GoodSteps.splice
#print axioms anchored_step
end
end KiwiLean.P5e.Bonus
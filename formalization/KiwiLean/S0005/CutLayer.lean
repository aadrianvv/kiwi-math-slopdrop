import KiwiLean.S0005.CutPlan

/-! S0005. The probability of a successful pair of standardized
increments on opposite sides of a candidate cut is independent of
its location and of the size of the two intervals. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

def back (W : ℝ → Ω → ℂ) (a b : ℝ) := history (reverse (segment W a b)) 1
def front (W : ℝ → Ω → ℂ) (a b : ℝ) := history (segment W a b) 1

variable {a b : ℝ}

theorem win_back (W : ℝ → Ω → ℂ) (hab : a ≤ b) :
    Measurable[window W a b] (back W a b) := by
  let f (p : ℝ → ℂ) (x : ℝ) := p 1 - p (1-max 0 (min 1 x))
  have m : Measurable f := by unfold f; fun_prop
  have E : back W a b = f ∘ front W a b := by
    funext ω x
    have H : 1-max 0 (min 1 x) ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (max_le zero_le_one (min_le_left ..)),sub_le_self _ (le_max_left ..)⟩
    simp only [Function.comp_apply,f,front,history_eval H,history_eval (s:=1) ⟨zero_le_one,le_rfl⟩]
    rfl
  rw [E]
  exact m.comp (win_segment W hab)

@[instance_reducible] def outside (W : ℝ → Ω → ℂ) (t u v : ℝ) :=
  window W (t-v) (t-u) ⊔ window W (t+u) (t+v)

variable {t u v : ℝ}

theorem outside_mono {u' v' : ℝ} (W : ℝ → Ω → ℂ) (t : ℝ) (hu : u' ≤ u) (hv : v ≤ v') :
    outside W t u v ≤ outside W t u' v' :=
  sup_le_sup (win_mono W (Icc_subset_Icc (sub_le_sub_left hv _) (sub_le_sub_left hu _)))
    (win_mono W (Icc_subset_Icc (by linarith) (by linarith)))

theorem outside_inner (W : ℝ → Ω → ℂ) (t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    outside W t u v ≤ window W (t-v) (t+v) :=
  sup_le (win_mono W (Icc_subset_Icc le_rfl (by linarith)))
    (win_mono W (Icc_subset_Icc (by linarith) le_rfl))

namespace Plan
variable (P : Plan)

def option (W : ℝ → Ω → ℂ) (t u v : ℝ) (i : Fin P.n) :=
  back W (t-v) (t-u) ⁻¹' left P.ε (P.r i) ∩ front W (t+u) (t+v) ⁻¹' right P.ε (P.r i)

def layer (W : ℝ → Ω → ℂ) (t u v : ℝ) := ⋃ i, P.option W t u v i

theorem option_meas (W : ℝ → Ω → ℂ) (t : ℝ) (huv : u ≤ v) (i : Fin P.n) :
    MeasurableSet[outside W t u v] (P.option W t u v i) := by
  have hl := win_back W (sub_le_sub_left huv t) (strategy_meas P.ε (P.r i) 0 0)
  have hr := win_segment W (show t+u ≤ t+v by linarith) (strategy_meas P.ε (P.r i) 5 10)
  exact ((show window W (t-v) (t-u) ≤ outside W t u v from le_sup_left) _ hl).inter
    ((show window W (t+u) (t+v) ≤ outside W t u v from le_sup_right) _ hr)

theorem layer_meas (W : ℝ → Ω → ℂ) (t : ℝ) (huv : u ≤ v) :
    MeasurableSet[outside W t u v] (P.layer W t u v) :=
  MeasurableSet.iUnion (P.option_meas W t huv)

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem option_mass (h : Brownian μ W) (hu : 0 ≤ u) (huv : u < v) (ht : 0 ≤ t-v)
    (ht' : t+v ≤ 1) (i : Fin P.n) :
    μ.real (P.option W t u v i) =
      mass μ W (left P.ε (P.r i)) * mass μ W (right P.ε (P.r i)) := by
  have hL : t-v < t-u := by linarith
  have hR : t+u < t+v := by linarith
  have hl := win_back W hL.le (strategy_meas P.ε (P.r i) 0 0)
  have hr := win_segment W hR.le (strategy_meas P.ε (P.r i) 5 10)
  have ht0 : 0 ≤ t+u := by linarith
  refine (real_indep (win_indep h ht (by linarith) ht0 hR ht') hl hr).trans ?_
  exact congrArg₂ (· * ·)
    (mass_unique (h.segment ht hL (by linarith)).reverse h (strategy_meas _ _ _ _))
    (mass_unique (h.segment ht0 hR ht') h (strategy_meas _ _ _ _))

theorem layer_mass (h : Brownian μ W) (hu : 0 ≤ u) (huv : u < v) (ht : 0 ≤ t-v)
    (ht' : t+v ≤ 1) : μ.real (P.layer W t u v) = P.q μ W := by
  have hR := h.segment (show 0 ≤ t+u by linarith) (show t+u < t+v by linarith) ht'
  have sep : Set.Pairwise (↑(Finset.univ : Finset (Fin P.n)))
      (Function.onFun (AEDisjoint μ) (P.option W t u v)) := by
    intro i _ j _ hij
    change μ (P.option W t u v i ∩ P.option W t u v j) = 0
    suffices H : ∀ᵐ ω ∂μ, ω ∉ P.option W t u v i ∩ P.option W t u v j by
      simpa [ae_iff] using H
    filter_upwards [hR.history_continuous le_rfl,hR.start] with ω hw hz hω
    exact P.exclusive hij hw ((history_eval (s:=0) ⟨le_rfl,zero_le_one⟩ ω).trans hz)
      hω.1.2 hω.2.2
  have m : outside W t u v ≤ mΩ := sup_le (win_le h _ _) (win_le h _ _)
  have H := measureReal_biUnion_finset₀ sep
    (fun i _ => (m _ (P.option_meas W t huv.le i)).nullMeasurableSet)
  simpa only [Finset.mem_univ,Set.iUnion_true,layer,q,P.option_mass h hu huv ht ht'] using H

end Plan
#print axioms Plan.layer_mass
end KiwiLean.S0005.Cut

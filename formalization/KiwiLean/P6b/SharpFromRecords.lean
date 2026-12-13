import KiwiLean.P6b.LocalScore

/-! Discharge the original sequential bound by ruling out localized
records. Only the structural and analytic upper estimates remain
in the input to this final contradiction. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter Real
open scoped Topology
noncomputable section

def RecordsSharp (t : ℕ) (H : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ (f : ℕ → GraphPoint) (ε : ℕ → ℝ) (ρ : ℝ),
    0 < ρ →
    (∀ j, 2 < (f j).n) →
    Tendsto (fun j ↦ (f j).n) atTop atTop →
    Tendsto (fun j ↦ (f j).p) atTop (𝓝 p) →
    (∀ j, ρ ≤ (f j).score t H) →
    Tendsto ε atTop (𝓝 0) →
    (∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (f j) 4 (ε j)) →
    ∀ η > 0, ∀ᶠ j in atTop, (f j).vol ≤ (1+η)*(f j).C t H

theorem sharp_from_records {t : ℕ} {H : ℝ → ℝ} {p : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hsharp : RecordsSharp t H p) (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p)) :
    ∀ η > 0, ∀ᶠ j in atTop, (g j).vol ≤ (1+η)*(g j).C t H := by
  intro η hη
  by_contra! hbad
  have H := localized_graph_records h ht hl hu hη g hn hp
    (hbad.mono fun _ hj ↦ hj.le)
  obtain ⟨f,hn',hp',_,hs,hr⟩ := H
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn'.eventually (eventually_gt_atTop 2))
  let F (j : ℕ) := f (j+N)
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hN' := tendsto_add_atTop_nat N
  have hnF := hn'.comp hN'
  have hpF := hp'.comp hN'
  have heF := he.comp hN'
  have hη' : 0 < Real.log (1+η) := Real.log_pos (by linarith)
  have Hun := hsharp F (e ∘ fun j ↦ j+N) (Real.log (1+η)) hη'
    (fun j ↦ hN (j+N) (by omega)) hnF hpF (fun j ↦ hs (j+N)) heF
    (fun j ↦ hr (j+N)) (η/2) (by positivity)
  have hcontra : ∀ᶠ j : ℕ in atTop, False := by
    filter_upwards [Hun,hpF.eventually_const_lt hl,hpF.eventually_lt_const hu]
      with j hv hlo hhi
    have hc := (F j).C_pos (H:=H) ht hlo hhi
    have hh := Real.exp_le_exp.mpr (hs (j+N))
    change Real.exp (Real.log (1+η)) ≤
      Real.exp (Real.log ((F j).vol/(F j).C t H)) at hh
    rw [Real.exp_log (by linarith : 0 < 1+η),
      Real.exp_log (div_pos (F j).vol_pos hc)] at hh
    have hf := (le_div_iff₀ hc).mp hh
    exact (mul_lt_mul_of_pos_right (show 1+η/2 < 1+η by linarith) hc).not_ge (hf.trans hv)
  obtain ⟨_,hfals⟩ := hcontra.exists
  exact hfals

#print axioms sharp_from_records
end
end KiwiLean.P6b

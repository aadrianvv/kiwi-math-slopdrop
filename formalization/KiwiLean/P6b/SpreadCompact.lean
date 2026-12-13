import Mathlib

/-! Compactness bookkeeping for the corrected collision inequality.
A positive limiting slope controls the integer offset, and the same
inequality then bounds every square-root displacement. -/
namespace KiwiLean.P6b.Spread
open Finset Filter
open scoped Topology
noncomputable section

private theorem subs {X : Type} [MetricSpace X] {f : ℕ → X}
    {A : Set X} (hA : IsCompact A) (hf : ∀ᶠ i in atTop, f i ∈ A) :
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 x) := by
  classical
  obtain ⟨i₀,hi₀⟩ := hf.exists
  let g (i : ℕ) := if f i ∈ A then f i else f i₀
  have hg (i : ℕ) : g i ∈ A := by unfold g; split <;> assumption
  obtain ⟨x,_,φ,hφ,hx⟩ := hA.tendsto_subseq hg
  refine ⟨φ,x,hφ,hx.congr' ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hf] with i hi
  simp [Function.comp,g,hi]

theorem defect_compact {I : Type} [Fintype I] {U A Z B C : ℕ → ℝ} {w : ℕ → I → ℝ}
    {a z b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hA : Tendsto A atTop (𝓝 a)) (hZ : Tendsto Z atTop (𝓝 z))
    (hB : Tendsto B atTop (𝓝 b)) (hC : Tendsto C atTop (𝓝 c))
    (he : ∀ᶠ j in atTop, (∑ i, w j i^2)+2*Z j ≤ 2*A j*U j)
    (hg : ∀ᶠ j in atTop, C j*U j ≤ B j) :
    ∃ (φ : ℕ → ℕ) (d : ℝ) (u : I → ℝ), StrictMono φ ∧
      Tendsto (U ∘ φ) atTop (𝓝 d) ∧
      (∀ i, Tendsto (fun j ↦ w (φ j) i) atTop (𝓝 (u i))) ∧
      (∑ i, u i^2)+2*z ≤ 2*a*d := by
  have h₁ := hZ.div hA ha.ne'
  have h₂ := hB.div hC hc.ne'
  have hU : ∀ᶠ j in atTop, U j ∈ Set.Icc (z/a-1) (b/c+1) := by
    filter_upwards [he,hg,hA.eventually_const_lt ha,hC.eventually_const_lt hc,
      h₁.eventually_const_lt (sub_lt_self _ zero_lt_one),
      h₂.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)] with j hj hk h₃ h₄ hl hu
    have hs : 0 ≤ ∑ i, w j i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨hl.le.trans ((div_le_iff₀ h₃).mpr ?_),le_trans ((le_div_iff₀ h₄).mpr ?_) hu.le⟩
    · linarith only [hs,hj]
    · rwa [mul_comm]
  obtain ⟨φ,d,hφ,hd⟩ := subs isCompact_Icc hU
  have hbound := (((hA.comp hφ.tendsto_atTop).const_mul 2).mul hd).sub
    ((hZ.comp hφ.tendsto_atTop).const_mul 2)
  let M := 2*a*d-2*z+1
  let T := Set.pi Set.univ (fun _ : I ↦ Set.Icc (-(M+1)) (M+1))
  have hT : IsCompact T := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hw : ∀ᶠ j in atTop, (w ∘ φ) j ∈ T := by
    filter_upwards [hφ.tendsto_atTop.eventually he,
      hbound.eventually_lt_const (show 2*a*d-2*z < M by unfold M; linarith)] with j hj hb'
    change 2*A (φ j)*U (φ j)-2*Z (φ j) < M at hb'
    intro i _
    have hi : w (φ j) i^2 ≤ ∑ k, w (φ j) k^2 :=
      single_le_sum (f := fun k ↦ w (φ j) k^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    change w (φ j) i ∈ Set.Icc (-(M+1)) (M+1)
    constructor <;> nlinarith only [hi,hj,hb',sq_nonneg (w (φ j) i+1/2),sq_nonneg (w (φ j) i-1/2)]
  obtain ⟨ψ,u,hψ,hu⟩ := subs hT hw
  let ρ := φ ∘ ψ
  have hρ : StrictMono ρ := hφ.comp hψ
  have hdu : Tendsto (U ∘ ρ) atTop (𝓝 d) := hd.comp hψ.tendsto_atTop
  have hwu (i : I) : Tendsto (fun j ↦ w (ρ j) i) atTop (𝓝 (u i)) := tendsto_pi_nhds.mp hu i
  have h₃ := (tendsto_finsetSum univ (fun i _ ↦ (hwu i).pow 2)).add
    ((hZ.comp hρ.tendsto_atTop).const_mul 2)
  have h₄ := ((hA.comp hρ.tendsto_atTop).const_mul 2).mul hdu
  exact ⟨ρ,d,u,hρ,hdu,hwu,le_of_tendsto_of_tendsto h₃ h₄ (hρ.tendsto_atTop.eventually he)⟩

#print axioms defect_compact
end
end KiwiLean.P6b.Spread

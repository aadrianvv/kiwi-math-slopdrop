import KiwiLean.P6b.ProfileOffsets

/-! Compactness of the maximizing index in the lattice problem.
No assumption on the phase, including a Diophantine condition or an
exclusion of exact integer targets, is needed. -/
namespace KiwiLean.P6b.Spread
open Filter
open scoped Topology
noncomputable section

variable {t K : ℕ} {p d : ℝ} {N j : ℕ → ℕ}

private theorem fixed_cost_subseq (hγ : 0 ≤ gamma t p)
    (hw : ∀ᶠ i in atTop, OffsetWindow t p (N i)) :
    ∃ (ψ : ℕ → ℕ) (k : ℕ), StrictMono ψ ∧ ∀ i, OffsetWindow t p (N (ψ i)) ∧
      penalty t p (N (ψ i)) (chosen t p (N (ψ i))) = k := by
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp (gamma t p))
  let C (i : ℕ) := penalty t p (N i) (chosen t p (N i))
  have hex : ∃ k : Fin L, ∃ᶠ i in atTop, OffsetWindow t p (N i) ∧ C i = k.val := by
    by_contra hb
    have hh : ∀ᶠ i in atTop, ∀ k : Fin L, ¬ (OffsetWindow t p (N i) ∧ C i = k.val) := by
      refine eventually_all.mpr fun k ↦ ?_
      by_contra hbad
      exact hb ⟨k,hbad⟩
    obtain ⟨i,wi,hi⟩ := (hw.and hh).exists
    have h₀ : (C i:ℝ)+1 ≤ Real.exp (gamma t p) := bestIndex_cost hγ wi.free
    have h₁ : (C i:ℝ) < L := by linarith only [h₀,hL]
    exact hi ⟨C i,Nat.cast_lt.mp h₁⟩ ⟨wi,rfl⟩
  obtain ⟨k,hk⟩ := hex
  obtain ⟨ψ,hψ,hpψ⟩ := exists_seq_forall_of_frequently hk
  obtain ⟨θ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hψ
  exact ⟨ψ ∘ θ,k.val,hφ,fun i ↦ hpψ (θ i)⟩

/-- Only a vanishing displacement can incur a nonzero bounded
lattice cost. A negative limiting displacement would cost unboundedly. -/
theorem offset_compatible (ht : 1 ≤ t) (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-target t p (N i)) atTop (𝓝 d))
    (hj : ∀ᶠ i in atTop, j i ≤ N i ∧ (j i:ℝ)-target t p (N i) ≤ 2 ∧
      penalty t p (N i) (j i) = K) :
    0 ≤ d ∧ (0 < d → K = 0) := by
  have hw := hN.eventually (eventually_window ht hl hu)
  have hs : Tendsto (fun i ↦ slopeScale t p (N i)) atTop atTop :=
    (slopeScale_atTop ht hl hu).comp hN
  constructor
  · have hh := (hs.const_div_atTop (K:ℝ)).neg
    rw [neg_zero] at hh
    refine le_of_tendsto_of_tendsto hh hd ?_
    filter_upwards [hw,hj,hs.eventually (eventually_gt_atTop 0)] with i w hi hpos
    have h₁ := w.lower (j i) hi.1
    rw [hi.2.2] at h₁
    rw [neg_le, le_div_iff₀ hpos]
    linarith only [h₁]
  · intro hpos
    have hh : ∀ᶠ _i in (atTop : Filter ℕ), K = 0 := by
      filter_upwards [hw,hj,hd.eventually_const_lt (half_lt_self hpos),
        hs.eventually (eventually_ge_atTop ((9*(t:ℝ)+4)/(d/2))),
        hs.eventually (eventually_ge_atTop 0)] with i w hi hdi hsi h₀
      rw [← hi.2.2]
      exact w.upper _ hi.1 ((half_pos hpos).trans hdi).le hi.2.1
        (((div_le_iff₀ (half_pos hpos)).mp hsi).trans (mul_le_mul_of_nonneg_left hdi.le h₀))
    exact hh.exists.choose_spec

theorem profile_selection (ht : 1 ≤ t) (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop) :
    ∃ (φ : ℕ → ℕ) (d : ℝ) (K : ℕ), StrictMono φ ∧ 0 ≤ d ∧ (0 < d → K = 0) ∧
      Tendsto (fun i ↦ (chosen t p (N (φ i)):ℝ)-target t p (N (φ i))) atTop (𝓝 d) ∧
      (∀ᶠ i in atTop, penalty t p (N (φ i)) (chosen t p (N (φ i))) = K) ∧
      Tendsto (fun i ↦ profileMax t p (N (φ i))) atTop
        (𝓝 (Real.exp (-(gamma t p)*d)/((K:ℝ)+1))) := by
  have hγ := (gamma_pos ht hl hu).le
  obtain ⟨ψ,k,hψ,hk⟩ := fixed_cost_subseq hγ (hN.eventually (eventually_window ht hl hu))
  have hin (i : ℕ) : (chosen t p (N (ψ i)):ℝ)-target t p (N (ψ i)) ∈ Set.Icc (-1:ℝ) 2 :=
    bestIndex_range (gamma t p) (penalty t p (N (ψ i))) (hk i).1.nonneg
  obtain ⟨d,_,θ,hθ,hd⟩ := isCompact_Icc.tendsto_subseq hin
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  have hd' : Tendsto (fun i ↦ (chosen t p (N (φ i)):ℝ)-target t p (N (φ i))) atTop (𝓝 d) :=
    hd
  have hh := offset_compatible ht hl hu (hN.comp hφ.tendsto_atTop)
    (j := fun i ↦ chosen t p (N (φ i))) (K := k) hd' (Eventually.of_forall fun i ↦
      ⟨(bestIndex_bounds (gamma t p) (target t p (N (φ i))) (penalty t p (N (φ i)))).2.trans
        (hk (θ i)).1.fits, (hin (θ i)).2, (hk (θ i)).2⟩)
  refine ⟨φ,d,k,hφ,hh.1,hh.2,hd',Eventually.of_forall (fun i ↦ (hk (θ i)).2),?_⟩
  refine ((hd'.const_mul (-(gamma t p))).rexp.div_const ((k:ℝ)+1)).congr' ?_
  refine Eventually.of_forall fun i ↦ ?_
  have hi := (hk (θ i)).1.score hγ
  rw [offsetScore, (hk (θ i)).2] at hi
  exact hi

#print axioms offset_compatible
#print axioms profile_selection
end
end KiwiLean.P6b.Spread

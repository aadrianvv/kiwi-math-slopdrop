import KiwiLean.P6b.ColorFactor
import KiwiLean.P6b.ExactComparison
import KiwiLean.P6b.ExactEndpoint

/-! Test the ordered nonedge identity with arbitrary fixed lower
bounds on D/n and D. No prior upper bound on D/n is needed. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I] {t k l : ℕ} {p ρ σ ζ : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

theorem weight_lower (h : Near t H p i₀ ρ σ G c) (prof : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hI : Fintype.card I = t+1)
    (hg : UniformGood G c) :
    ∀ᶠ j in atTop, σ/2 ≤ classRatio t H p (c j) := by
  obtain ⟨δ,P⟩ := params_exists prof ht hl hu i₀ hI (by norm_num : (1:ℝ) < 2)
  have hs : ∀ᶠ j in atTop, ∀ i, smallMass t p / 2 < partMass (c j) i :=
    eventually_all.mpr fun i ↦ (h.hm i).eventually_const_lt (P.lb i)
  filter_upwards [h.order_top.eventually P.chamber,hs,hg δ P.hδ,h.hratio,
    h.hn.eventually (eventually_gt_atTop 0),
    h.order_top.eventually (movingB_pos H ht hl hu)] with j hj hm hd hv hn hb
  have hh := hj _ (G j) (c j) (fun i ↦ ((lt_div_iff₀ hn).mp (hm i)).le) (fun x ↦ (hd x).1)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  refine hv.trans ((div_le_div_of_nonneg_right hh hb.le).trans_eq ?_)
  rw [mul_div_assoc,mul_comm 2]
  rfl

set_option maxHeartbeats 650000 in
theorem force_defects (h : Near t H p i₀ ρ σ G c) (prof : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hI : Fintype.card I = t+1)
    (hg : UniformGood G c)
    (ho : Saturates t p (fun j ↦ Fintype.card (V j)) (fun j ↦ rel t H p (G j)))
    (hk : ∀ j, internalCount (G j) (c j) = k)
    (hζ : 0 ≤ ζ) (hm : ∀ j, ζ*Fintype.card (V j) ≤ (missingCount (G j) (c j):ℝ))
    (hl' : ∀ j, k - missingCount (G j) (c j) ≤ l) :
    k ≤ ⌈Real.exp (2*gamma t p)⌉₊ ∧ ζ = 0 ∧ k ≤ l := by
  let N (j : ℕ) := Fintype.card (V j)
  let m j i := (colorPart (c j) i).card
  let Z (j : ℕ) := ζ-(k:ℝ)/N j
  have hz : Tendsto Z atTop (𝓝 ζ) := by
    simpa only [sub_zero] using (h.hn.const_div_atTop (k:ℝ)).const_sub ζ
  have hs : ∀ᶠ j in atTop, ∑ i, m j i = N j := by
    refine Eventually.of_forall fun j ↦ ?_
    exact KiwiLean.P6b.color_total (c j)
  have hc : ∀ᶠ j in atTop, (∑ i, (m j i:ℝ)^2) + 2*(N j:ℝ)*Z j ≤ cap p (N j)*(N j:ℝ)^2 := by
    filter_upwards [h.hcap,h.hn.eventually (eventually_gt_atTop 0)] with j hj hn
    have hh := defect_density (G j) (c j)
    rw [hk j] at hh
    dsimp only [m,N,Z]
    rw [mul_sub,mul_assoc 2 _ (_ / _),mul_div_cancel₀ _ hn.ne']
    linarith only [hh,hm j,mul_le_mul_of_nonneg_left hj (sq_nonneg (Fintype.card (V j):ℝ))]
  have hmass (i : I) : Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (branchMass t p i₀ i)) := h.hm i
  obtain ⟨φ,d,R,hφ,hd,_,hoff,hR,_,hB,hzero⟩ :=
    factorial_upper i₀ hI prof ht hl hu (gamma_pos ht hl hu) h.order_top
      ((cap_tendsto p).comp h.order_top) hz hζ hs hmass hc
      (half_pos h.hσ) (weight_lower h prof ht hl hu hI hg)
  have hφ' := hφ.tendsto_atTop
  refine forced_cost ht hl hu (ho.comp hφ') (h.order_top.comp hφ') (j := fun n ↦ m (φ n) i₀)
    hoff hd hζ hB (fun he ↦ ⟨(hzero he).1,(hzero he).2.1⟩) ?_ ?_
  · filter_upwards [hφ'.eventually h.hcap] with j hj
    have hh := penalty_le_defect ht hI (G (φ j)) (c (φ j)) i₀ hj
    rw [hk] at hh
    exact hh.trans (hl' (φ j))
  · intro C hC ξ hξ
    obtain ⟨δ,P⟩ := params_exists prof ht hl hu i₀ hI hC
    have hh := edge_test_limit (h.sub hφ') P
      ((hφ'.eventually (hg δ P.hδ)).mono fun _ hj x ↦ (hj x).1) hR k ξ hξ
    filter_upwards [hh] with j hj
    exact hj (hk (φ j)).ge

#print axioms weight_lower
#print axioms force_defects
end
end KiwiLean.P6b.Exact

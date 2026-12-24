import KiwiLean.P6b.ProbeDensity

/-! The exact simultaneous deletion multiplier. The ordered nonedges
in the exceptional block are included in r, so the scalar Taylor
lemma is used with d=0 even when many vertices are deleted. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Deletion Finset Filter
open scoped Topology Classical
noncomputable section

variable {U : Type} [Fintype U] {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
  {H : ℝ → ℝ} {t : ℕ} {p : ℝ} {z : U → ℝ}

theorem split_limit (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (e : ∀ j, W j ⊕ U ≃ V j)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u))) :
    Tendsto (fun j ↦ (Fintype.card (W j) : ℝ)) atTop atTop ∧
    Tendsto (fun j ↦ density ((G j).comap (baseMap (e j)))) atTop (𝓝 p) ∧
    Tendsto (fun j ↦ graphB t H (G j) / graphB t H ((G j).comap (baseMap (e j)))) atTop
      (𝓝 (∏ u, deletionMultiplier (largeMass t p) (smallMass t p) (z u))) := by
  let c : ℝ := Fintype.card U
  let n (j : ℕ) : ℝ := Fintype.card (V j)
  let r (j : ℕ) := n j * (∑ u, nonadjFrac (G j) (returned (e j) u)) -
    diagonalBlock (G j) (e j)/2
  let y (j : ℕ) := density ((G j).comap (baseMap (e j)))
  have hb : Tendsto (fun j ↦ diagonalBlock (G j) (e j)/n j) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall fun j ↦ (diagonal_bounds (G j) (e j)).1)
      (Eventually.of_forall fun j ↦ (diagonal_bounds (G j) (e j)).2) hn
  have hr : Tendsto (fun j ↦ r j/n j) atTop (𝓝 (∑ u, z u)) := by
    have hh := (tendsto_finsetSum univ (fun u _ ↦ hz u)).sub (hb.div_const 2)
    rw [zero_div,sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    change 0 < n j at hj
    dsimp only [r]
    field_simp
  have hd : ∀ᶠ j in atTop, (n j-c)^2*y j + 2*r j = (n j)^2*density (G j) + 0 := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    have hh := split_density (G j) (e j) hj
    rw [split_card (e j)] at hh
    dsimp only [n,c,y,r]
    linarith only [hh]
  have h₀ : ∀ᶠ _j : ℕ in atTop, (0:ℝ) ≤ 0 := Eventually.of_forall fun _ ↦ le_rfl
  have h₄ : ∀ᶠ _j : ℕ in atTop, (0:ℝ) ≤ 4 := Eventually.of_forall fun _ ↦ by norm_num
  have htay := normalizer_limit (α := (t:ℝ)/2) (c := c) (y := y) (d := fun _ ↦ 0)
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu).ne'
    (profile_strict h ht hl hu) hn hx hr h₀ h₄ hd
  refine ⟨?_,(step_limits (c := c) (y := y) (d := fun _ ↦ 0) hn hx hr h₀ h₄ hd).1,?_⟩
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hn.eventually (eventually_ge_atTop (b+c))] with j hj
    rw [split_card (e j)]
    exact le_sub_iff_add_le.mpr hj
  · have he : Real.exp (-c*H p + (2*c*p-2*(∑ u,z u))*entropySlope t p) =
        ∏ u, deletionMultiplier (largeMass t p) (smallMass t p) (z u) := by
      simp_rw [← profile_factor h ht hl hu,deletionFactor]
      rw [← Real.exp_sum,sum_sub_distrib,← mul_sum,sum_sub_distrib,
        sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
      unfold c
      congr 1
      ring
    rw [he] at htay
    refine htay.congr' (Eventually.of_forall fun j ↦ ?_)
    simp only [graphB,split_card (e j),c,y]

#print axioms split_limit
end
end KiwiLean.P6b.Fibers

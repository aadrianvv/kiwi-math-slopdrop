import KiwiLean.P6b.ProbeFrame
import KiwiLean.P6b.ExtremalScale
import KiwiLean.P6a.NearVolume

/-! No saturation by edge deletion: such a deletion might destroy the
incomparability graph of the given poset. A positive score at the moving
cap forces the original graph density to converge, by P6a stability. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Fibers Filter
open scoped Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Nonempty (V j)] {p r : ℝ} {H : ℝ → ℝ} {t : ℕ}

theorem density_of_cap_score (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ Fintype.card (V j)) atTop atTop)
    (hcap : ∀ᶠ j in atTop, density (G j) ≤ cap p (Fintype.card (V j)))
    (hr : 0 < r)
    (hrel : ∀ᶠ j in atTop, r ≤ rel t H p (G j)) :
    Tendsto (fun j ↦ density (G j)) atTop (𝓝 p) ∧
    ∀ᶠ j in atTop, r/2 ≤ gridVolume (G j)/graphB t H (G j) := by
  obtain ⟨hp,hp'⟩ := branch_range ht hl hu
  have hn' : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hq := cap_tendsto_aux p hn'
  have hv := exponential_of_score (α := (t : ℝ)/2) (U := fun j ↦ gridVolume (G j))
    (profile_strict h ht hl hu).hasDerivAt.continuousAt
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu) (by positivity)
    hn' hq hr hrel
  have hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ,hδ,N,hN⟩ := density_stability h hp hp' (half_pos hε)
    filter_upwards [hn.eventually (eventually_ge_atTop N),hcap,
      hq.eventually_lt_const (lt_add_of_pos_right p hδ),hv δ hδ] with j hj hc hqj hvj
    rw [Real.dist_eq]
    exact (hN (V j) (G j) hj (hc.trans hqj.le) hvj).trans_lt (half_lt_self hε)
  refine ⟨hx,?_⟩
  have hf := ((prefactor_continuous t).tendsto p).comp hx
  have hf' := (((prefactor_continuous t).tendsto p).comp hq).const_mul 2
  have hgap := hf.eventually_lt hf' (by linarith only [prefactor_pos ht hl hu])
  filter_upwards [hrel,hcap,hn.eventually (movingB_pos H ht hl hu),
    graphB_pos G H ht hl hu hn' hx,hgap,hx.eventually_const_lt hp] with j hj hc hb hg hf₁ h₁
  let n := Fintype.card (V j)
  let a := density (G j)
  let b := cap p n
  have hb₁ : b ≤ 1 := cap_le_one hp'.le Fintype.card_pos
  have hH : H b ≤ H a := h.anti ⟨h₁,hc.trans hb₁⟩ ⟨h₁.trans_le hc,hb₁⟩ hc
  have he : Real.exp (-(n:ℝ)*H a) ≤ Real.exp (-(n:ℝ)*H b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hH (by simp))
  have hcmp : graphB t H (G j) ≤ 2*movingB t H p n := by
    have hpf : 0 ≤ prefactor t b := by unfold prefactor; positivity
    change normalizer (prefactor t) H ((t:ℝ)/2) n a ≤
      2*normalizer (prefactor t) H ((t:ℝ)/2) n b
    unfold normalizer
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf₁.le (by positivity)) he
      (Real.exp_pos _).le (by positivity)
  rw [le_div_iff₀ hg]
  refine (mul_le_mul_of_nonneg_left hcmp (half_pos hr).le).trans ?_
  calc
    _ = r*movingB t H p n := by ring
    _ ≤ _ := (le_div_iff₀ hb).mp hj

#print axioms density_of_cap_score
end
end KiwiLean.P6b.TwoPart

import KiwiLean.P6b.ReciprocalRigidity
import KiwiLean.P6b.BranchScore

/-! Compactness and reassignment at the reciprocal boundary.
A logarithmic score bounded below suffices: the lower bound may be
negative, which also allows scores approaching zero from below. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

private theorem error_le {J V : Type} [Fintype V] [Fintype J] [Nonempty V] (w : J → ℝ) (G : SimpleGraph V) (c : V → J)
    {η : ℝ} (hm : ∀ i, |partMass c i-w i| ≤ η)
    (he : (mismatch G.Adj (fun x y ↦ c x ≠ c y) : ℝ) ≤ η*(Fintype.card V : ℝ)^2) :
    partitionError w G c ≤ ((Fintype.card J : ℝ)+1)*η := by
  have hs : ∑ j, |partMass c j-w j| ≤ (Fintype.card J : ℝ)*η := by
    calc
      _ ≤ ∑ _j : J, η := sum_le_sum (fun i _ ↦ hm i)
      _ = _ := by simp
  have hd : editRate G c ≤ η := (div_le_iff₀ (by positivity)).mpr he
  rw [add_mul,one_mul]
  exact add_le_add hs hd

theorem pivot_lt_one {t : ℕ} (ht : 1 ≤ t) : pivot t < 1 :=
  (pivot_upper ht).trans_le ((div_le_one (Nat.cast_pos.mpr ht : 0 < (t:ℝ))).mpr
    (Nat.one_le_cast.mpr ht))

variable {H : ℝ → ℝ} {t : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Select *one* partition per graph so all part masses converge together
and the normalized edit count vanishes. No subsequence or choice of
deletion vertices appears in this conclusion. -/
theorem uniform_partitions (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hI : Fintype.card I = t+1)
    {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 (pivot t)))
    (hvol : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      Real.exp ((Fintype.card (V j) : ℝ)*(-H (pivot t)-δ)) ≤ gridVolume (G j)) :
    ∃ c : ∀ j, V j → I,
      (∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (pivot t))) ∧
      Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0) := by
  classical
  let w := fun _ : I ↦ pivot t
  obtain ⟨hs,hq,hE⟩ := uniform_law h I hI
  have hmin : ∀ j, ∃ c : V j → I, ∀ d : V j → I,
      partitionError w (G j) c ≤ partitionError w (G j) d := by
    intro j
    obtain ⟨c,_,hc⟩ := exists_min_image (univ : Finset (V j → I))
      (partitionError w (G j)) univ_nonempty
    exact ⟨c,fun d ↦ hc d (mem_univ _)⟩
  choose c hc using hmin
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, partitionError w (G j) (c j) < ε := by
    intro ε hε
    let L := (Fintype.card I : ℝ)+1
    have hL : 0 < L := by unfold L; positivity
    let η := ε/2/L
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨δ,hδ,N,hN⟩ := graph_stability h (pivot_pos t) (pivot_lt_one ht) w
      (fun _ ↦ (pivot_pos t).le) hs hq hE hη
    filter_upwards [hn.eventually (eventually_gt_atTop (N : ℝ)),
      hx.eventually (gt_mem_nhds (show pivot t < pivot t+δ by linarith)),hvol δ hδ] with j hj hp hv
    have hj' : N < Fintype.card (V j) := by exact_mod_cast hj
    let _ : Nonempty (V j) := Fintype.card_pos_iff.mp (Nat.zero_le N |>.trans_lt hj')
    obtain ⟨d,hd,he⟩ := hN (V j) (G j) hj'.le hp.le hv
    have hcost : partitionError w (G j) d ≤ L*η := error_le _ _ _ hd he
    apply lt_of_le_of_lt ((hc j d).trans hcost)
    unfold η
    rw [mul_div_cancel₀ _ hL.ne']
    linarith
  refine ⟨c,?_,?_⟩
  · intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with j hj
    rw [Real.dist_eq]
    exact (error_mass w (G j) (c j) i).trans_lt hj
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (editRate_nonneg _ _)]
    exact (error_edit w (G j) (c j)).trans_lt hj

/-- Actual selected reciprocal records eventually have independent
classes and uniformly few missing cross edges, with no stability
partition or evaluated-deletion oracle assumed. -/
theorem graph_record_core {ρ : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hI : Fintype.card I = t+1)
    (g : ℕ → GraphPoint) (large : ∀ j, 2 < (g j).n)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (score t H) (g j) 4 (ε j))
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hscore : ∀ᶠ j in atTop, ρ ≤ score t H (g j)) :
    ∃ (d : ∀ j, (g j).V → I) (Δ : ℕ → ℕ),
      PartLimits (v := fun _ ↦ pivot t) g d ∧
      Tendsto (fun j ↦ (Δ j:ℝ) / (g j).n) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, ∀ u, (crossMiss (g j).graph (d j) u).card ≤ Δ j) ∧
      (∀ᶠ j in atTop, ∀ u w, (g j).graph.Adj u w → d j u ≠ d j w) := by
  have hnR : Tendsto (fun j ↦ ((g j).n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨hs,_,hentropy⟩ := uniform_law h I hI
  have hratio : ∀ᶠ j in atTop, Real.exp ρ ≤ (g j).vol / graphModel t H (g j).graph := by
    filter_upwards [hscore] with j hj
    have hh := Real.exp_le_exp.mpr hj
    rw [score,Real.exp_log (div_pos (g j).vol_pos (graphModel_pos t H (g j).graph))] at hh
    exact hh
  have hexp := exponential_of_score (C := fun _ ↦ scale t)
    (α := (t:ℝ)/2) (U := fun j ↦ (g j).vol)
    (tangent_strict h ht).hasDerivAt.continuousAt
    continuousAt_const (scale_pos t) (by positivity)
    hnR hp (Real.exp_pos ρ) hratio
  rw [tangent_pivot] at hexp
  have hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
      ((∑ _i : I, pivot t * Real.log (pivot t))-e)) ≤ (g j).vol := by
    rw [neg_eq_iff_eq_neg.mp hentropy]
    exact hexp
  obtain ⟨c,hc,hm⟩ := uniform_partitions h ht hI
    (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph) hnR hp hexp
  have h₁ := oneDeletion_of_records g c ⟨hc,hm⟩ hs h ht
    (fun j ↦ lt_trans (by decide : 1 < 2) (large j)) ε he hr hn hp hvol
  have hsp := oneDeletion_sparse (V := fun j ↦ (g j).V) t
    (fun j ↦ (g j).graph) c hc h₁
  obtain ⟨d,Δ,hd,hde,hΔ,hcross,hind⟩ := reassign_independent
    (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph) c (fun _ ↦ pivot t)
    (fun _ ↦ pivot_pos t) hc hm hsp
    (fun d hd he' ↦ twoDeletion_of_records g d ⟨hd,he'⟩ hs
      h ht large ε he hr hn hp hvol)
  exact ⟨d,Δ,⟨hd,hde⟩,hΔ,hcross,hind⟩

#print axioms uniform_partitions
#print axioms graph_record_core
end
end KiwiLean.P6b.Reciprocal

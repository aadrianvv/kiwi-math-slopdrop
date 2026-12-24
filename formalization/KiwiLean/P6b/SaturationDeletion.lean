import KiwiLean.P6b.SharpGraph

/-! P6b §4: an arbitrary saturating sequence already has the same
deletion comparisons as the localized records in §3. The comparison
is uniform over all one- and two-vertex choices. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Deletion Filter
open scoped Topology
noncomputable section

variable {t : ℕ} {p : ℝ} {H : ℝ → ℝ}

/-- The sharp estimate applied at each graph's own density gives
a vanishing upper bound on the logarithmic score. -/
theorem sharp_score_upper (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, (g j).score t H ≤ ε := by
  have hh := sharp_graph_volume h ht hl hu (fun j ↦ (g j).V) (fun j ↦ (g j).graph)
    (tendsto_natCast_atTop_atTop.comp hn) hp ε he
  filter_upwards [hh,hp.eventually_const_lt hl,hp.eventually_lt_const hu] with j hj hjl hju
  have hc := (g j).C_pos (H:=H) ht hjl hju
  have hr : (g j).vol/(g j).C t H ≤ 1+ε := (div_le_iff₀ hc).mpr hj
  exact (Real.log_le_sub_one_of_pos (div_pos (g j).vol_pos hc)).trans (by linarith only [hr])

/-- In fact the estimate holds for every graph of the smaller size
whose density is within 4 divided by its order of the original density.
The finite deletion identities verify these tests for the actual drops. -/
theorem saturation_deletion_bound (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hratio : Tendsto (fun j ↦ (g j).vol/(g j).C t H) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (g j) 4 ε := by
  intro ε he
  by_contra! hbad
  obtain ⟨φ,hφ,hbad'⟩ := exists_seq_forall_of_frequently hbad
  have hfail (j : ℕ) : ∃ y : GraphPoint,
      y.n < (g (φ j)).n ∧ (g (φ j)).n ≤ y.n+2 ∧
      (y.n : ℝ)*|y.p-(g (φ j)).p| ≤ 4 ∧
      (g (φ j)).score t H + ε < y.score t H := by
    by_contra! hno
    exact hbad' j (fun y h₁ h₂ h₃ ↦ hno y h₁ h₂ h₃)
  choose y hy using hfail
  have hny : Tendsto (fun j ↦ (y j).n) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [(hn.comp hφ).eventually (eventually_ge_atTop (M+2))] with j hj
    exact Nat.le_of_add_le_add_right ((show M+2 ≤ (g (φ j)).n from hj).trans (hy j).2.1)
  have hpy : Tendsto (fun j ↦ (y j).p) atTop (𝓝 p) := by
    apply limit_of_shift (L := 4) (tendsto_natCast_atTop_atTop.comp hny) (hp.comp hφ)
    filter_upwards with j
    have hn' : 0 < ((y j).n : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α:=(y j).V))
    apply (le_div_iff₀ hn').mpr
    rw [mul_comm]
    exact (hy j).2.2.1
  have hscore : Tendsto (fun j ↦ (g j).score t H) atTop (𝓝 0) := by
    have hh := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    rw [Real.log_one] at hh
    exact hh
  have hlo : ∀ᶠ j in atTop, -(ε/2) < (g (φ j)).score t H :=
    (hscore.comp hφ).eventually_const_lt (neg_lt_zero.mpr (half_pos he))
  have hhi := sharp_score_upper h ht hl hu y hny hpy (half_pos he)
  obtain ⟨j,hj,hk⟩ := (hlo.and hhi).exists
  linarith only [hj,hk,(hy j).2.2.2]

/-- Diagonalize the tolerance without thinning the original sequence.
Only a finite initial segment is discarded. -/
theorem saturation_record_tail (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hratio : Tendsto (fun j ↦ (g j).vol/(g j).C t H) atTop (𝓝 1)) :
    ∃ (N : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      (∀ j, 2 < (g (j+N)).n) ∧
      ∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H)
        (g (j+N)) 4 (ε j) := by
  let e (k : ℕ) := 1/((k : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcut (k : ℕ) := eventually_atTop.mp
    (saturation_deletion_bound h ht hl hu g hn hp hratio (e k) (by unfold e; positivity))
  choose M hM using hcut
  let K (j : ℕ) := Nat.findGreatest (fun k ↦ M k ≤ j) j
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (M k)] with j hj hk
    exact Nat.le_findGreatest (P := fun i ↦ M i ≤ j) hj hk
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hn.eventually (eventually_gt_atTop 2))
  let N := max B (M 0)
  refine ⟨N,fun j ↦ e (K (j+N)),(he.comp hK).comp (tendsto_add_atTop_nat N),?_,?_⟩
  · intro j
    exact hB (j+N) ((le_max_left B (M 0)).trans (Nat.le_add_left _ _))
  · intro j
    apply hM (K (j+N)) (j+N)
    exact Nat.findGreatest_spec (P := fun i ↦ M i ≤ j+N) (Nat.zero_le _)
      ((le_max_right B (M 0)).trans (Nat.le_add_left _ _))

#print axioms sharp_score_upper
#print axioms saturation_deletion_bound
#print axioms saturation_record_tail
end
end KiwiLean.P6b

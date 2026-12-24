import KiwiLean.P6a.GraphRates
import KiwiLean.P6b.DeletionProfile
import KiwiLean.P6b.DeletionRecord

/-! A uniform sublinear upper bound for the logarithmic relative score
on every closed subinterval of an open interior branch. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter Real
open scoped Topology
noncomputable section

structure GraphPoint where
  V : Type
  fintype : Fintype V
  decEq : DecidableEq V
  nonempty : Nonempty V
  graph : SimpleGraph V
  decAdj : DecidableRel graph.Adj

attribute [instance] GraphPoint.fintype GraphPoint.decEq GraphPoint.nonempty GraphPoint.decAdj

def GraphPoint.n (g : GraphPoint) := Fintype.card g.V
def GraphPoint.p (g : GraphPoint) := density g.graph
def GraphPoint.vol (g : GraphPoint) := gridVolume g.graph
def GraphPoint.C (t : ℕ) (H : ℝ → ℝ) (g : GraphPoint) := graphB t H g.graph
def GraphPoint.score (t : ℕ) (H : ℝ → ℝ) (g : GraphPoint) := Real.log (g.vol / g.C t H)

theorem GraphPoint.vol_pos (g : GraphPoint) : 0 < g.vol := by
  have hn := gridVolume_nonneg g.graph
  by_contra! h
  have he : gridVolume g.graph = 0 := h.antisymm hn
  have H := volume_product g.graph
  rw [he,mul_zero,zero_mul] at H
  norm_num at H

theorem GraphPoint.C_pos {t : ℕ} {H : ℝ → ℝ} (g : GraphPoint) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < g.p) (hu : g.p < 1/(t : ℝ)) : 0 < g.C t H := by
  have hc := prefactor_pos ht hl hu
  have hn : (0 : ℝ) < g.n := by exact_mod_cast (Fintype.card_pos (α:=g.V))
  unfold GraphPoint.C graphB normalizer
  exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos hn _)) (Real.exp_pos _)

theorem log_normalizer_rate {n p : ℕ → ℝ} {q α : ℝ} {C H : ℝ → ℝ}
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop (𝓝 q))
    (hC : ContinuousAt C q) (hH : ContinuousAt H q) (hc : 0 < C q) :
    Tendsto (fun j ↦ Real.log (normalizer C H α (n j) (p j)) / n j) atTop (𝓝 (-H q)) := by
  have hC' := hC.tendsto.comp hp
  have hH' := hH.tendsto.comp hp
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp hC'
  have ha := hlog.div_atTop hn
  have hb : Tendsto (fun j ↦ Real.log (n j) / n j) atTop (𝓝 0) := by
    have H := (Real.isLittleO_log_id_atTop.comp_tendsto hn).tendsto_div_nhds_zero
    exact H
  have H := (ha.add (hb.const_mul α)).sub hH'
  rw [mul_zero,add_zero,zero_sub] at H
  refine H.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop (0:ℝ)), hC'.eventually_const_lt hc] with j hj hc'
  simp only [Function.comp_apply] at hc' ⊢
  unfold normalizer
  rw [Real.log_mul (mul_ne_zero hc'.ne' (Real.rpow_pos_of_pos hj _).ne') (Real.exp_pos _).ne',
    Real.log_mul hc'.ne' (Real.rpow_pos_of_pos hj _).ne',
    Real.log_rpow hj, Real.log_exp]
  field_simp
  ring

theorem graph_local_sublinear {t : ℕ} {H : ℝ → ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    {q ρ : ℝ} (hl : 1/((t : ℝ)+1) < q-ρ) (hu : q+ρ < 1/(t : ℝ)) :
    LocalSublinear GraphPoint.n GraphPoint.p (GraphPoint.score t H) q ρ := by
  intro ε hε
  by_contra! hbad
  choose g hsize hdens hscore using hbad
  have hin (j : ℕ) : (g j).p ∈ Set.Icc (q-ρ) (q+ρ) := by
    rcases abs_le.mp (hdens j) with ⟨hl',hu'⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p,hp,φ,hφ,hpφ⟩ := isCompact_Icc.tendsto_subseq hin
  let G (j : ℕ) := g (φ j)
  have hn : Tendsto (fun j ↦ (G j).n) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop M)] with j hj
    exact hj.trans (hsize (φ j))
  have hp' : Tendsto (fun j ↦ (G j).p) atTop (𝓝 p) := hpφ
  have hlo := hl.trans_le hp.1
  have hhi := hp.2.trans_lt hu
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp0 : 0 < p := (by positivity : 0 < 1/((t : ℝ)+1)).trans hlo
  have hp1 : p < 1 := hhi.trans_le (div_le_one_of_le₀ ht' (by positivity))
  have hB := log_normalizer_rate (tendsto_natCast_atTop_atTop.comp hn) hp'
    ((prefactor_continuous t).continuousAt) (profile_strict h ht hlo hhi).hasDerivAt.continuousAt
    (prefactor_pos ht hlo hhi) (α := (t:ℝ)/2)
  obtain ⟨δ,hδ,N,hN⟩ := graph_rates h hp0 hp1 (show 0 < ε/4 by positivity)
  have hδ' : p < p+δ := by linarith
  have hB' : -H p - ε/4 < -H p := by linarith
  obtain ⟨j,hj,hden,hjB⟩ := (show ∀ᶠ j in atTop,
      N ≤ (G j).n ∧ (G j).p < p+δ ∧ -H p-ε/4 < Real.log ((G j).C t H)/(G j).n from by
    filter_upwards [hn.eventually (eventually_ge_atTop N),
      hp'.eventually_lt_const hδ', hB.eventually_const_lt hB'] with j hj hd hb
    exact ⟨hj,hd,hb⟩).exists
  have hrate := (hN (G j).V (G j).graph hj hden.le).1
  have hvol : Real.log (G j).vol ≤ (G j).n * (-H p + ε/4) :=
    (Real.log_le_log (G j).vol_pos hrate).trans_eq (Real.log_exp _)
  have hn₀ : (0:ℝ) < (G j).n := by exact_mod_cast (Fintype.card_pos (α:=(G j).V))
  have hC₀ := (G j).C_pos (H:=H) ht (hl.trans_le (hin (φ j)).1) ((hin (φ j)).2.trans_lt hu)
  have hs := hscore (φ j)
  change ε * (G j).n < (G j).score t H at hs
  rw [GraphPoint.score,Real.log_div (G j).vol_pos.ne' hC₀.ne'] at hs
  have hbn := (lt_div_iff₀ hn₀).mp hjB
  nlinarith only [hvol,hs,hbn,mul_pos hε hn₀]

/-- Any fixed fractional failure of the upper bound produces a sequence
of graph records that retains the violation and is stable under deletion. -/
theorem localized_graph_records {t : ℕ} {H : ℝ → ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    {q η : ℝ} (hl : 1/((t : ℝ)+1) < q) (hu : q < 1/(t : ℝ)) (hη : 0 < η)
    (g : ℕ → GraphPoint) (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 q))
    (hbad : ∃ᶠ j in atTop, (1+η)*(g j).C t H ≤ (g j).vol) :
    ∃ f : ℕ → GraphPoint, Tendsto (fun j ↦ (f j).n) atTop atTop ∧
      Tendsto (fun j ↦ (f j).p) atTop (𝓝 q) ∧
      Tendsto (fun j ↦ (f j).score t H/(f j).n) atTop (𝓝 0) ∧
      (∀ j, Real.log (1+η) ≤ (f j).score t H) ∧
      ∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (f j) 4
        (1/((j:ℝ)+1)) := by
  let ρ := min (q-1/((t:ℝ)+1)) (1/(t:ℝ)-q)/2
  have hm : 0 < min (q-1/((t:ℝ)+1)) (1/(t:ℝ)-q) :=
    lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hl' : 1/((t:ℝ)+1) < q-ρ := by
    dsimp [ρ]
    linarith only [hm,min_le_left (q-1/((t:ℝ)+1)) (1/(t:ℝ)-q)]
  have hu' : q+ρ < 1/(t:ℝ) := by
    dsimp [ρ]
    linarith only [hm,min_le_right (q-1/((t:ℝ)+1)) (1/(t:ℝ)-q)]
  have hu₀ := graph_local_sublinear h ht hl' hu'
  have hc : 0 < Real.log (1+η) := Real.log_pos (by linarith)
  have hfreq : ∃ᶠ j in atTop, Real.log (1+η) ≤ (g j).score t H := by
    apply hbad.mp
    filter_upwards [hp.eventually_const_lt hl,hp.eventually_lt_const hu] with j hjlo hjhi hj
    have hc' := (g j).C_pos (H:=H) ht hjlo hjhi
    exact Real.log_le_log (by linarith) ((le_div_iff₀ hc').mpr hj)
  have hb := badMargin_of_frequent GraphPoint.n GraphPoint.p (GraphPoint.score t H) q g hn hp hfreq
  exact deletion_records _ _ _ _ _ hρ hu₀ hc hb (by norm_num)

#print axioms localized_graph_records

#print axioms graph_local_sublinear
end
end KiwiLean.P6b

import KiwiLean.P6b.ReciprocalSharp
import KiwiLean.P6b.MovingEnvelope
import KiwiLean.P6a.Attainment

/-! The moving reciprocal cap for every graph, and its polar consequences
for the actual extension extrema. Deleting edges to saturation avoids a
separate compactness argument for densities far below the cap. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Extremes Filter
open scoped Topology Classical
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {ε : ℝ}

theorem sharp_along (h : Scalar.Profile H) (ht : 1 ≤ t)
    (g : ℕ → GraphPoint) (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hg : ∀ j, prob (g j).graph ≤ cap (pivot t) (g j).n) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ j in atTop, (g j).vol ≤ b * modelB t H (g j).n (shifted t (g j).n) := by
  let N (j : ℕ) := (g j).n
  have hnR : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hc (j : ℕ) : cap (pivot t) (N j) ≤ 1 :=
    cap_le_one (pivot_le_one t) (Fintype.card_pos (α := (g j).V))
  choose K hK using fun j ↦ saturate (g j).graph (hg j) (hc j)
  let f (j : ℕ) : GraphPoint :=
    ⟨(g j).V,inferInstance,inferInstance,inferInstance,K j,inferInstance⟩
  have hy : Tendsto (fun j ↦ cap (pivot t) (N j)) atTop (𝓝 (pivot t)) :=
    cap_tendsto_aux _ hnR
  have hstep : Tendsto (fun j ↦ (2:ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
    have heq : (fun j ↦ (2:ℝ)/(N j:ℝ)^2) = (fun j ↦ (2:ℝ)/N j/N j) := by
      funext j
      ring
    rw [heq]
    exact (hnR.const_div_atTop (2:ℝ)).div_atTop hnR
  have hx : Tendsto (fun j ↦ prob (K j)) atTop (𝓝 (pivot t)) := by
    have hlow := hy.sub hstep
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hy
      (fun j ↦ (hK j).2.2) (fun j ↦ (hK j).2.1)
  have hd : Tendsto (fun j ↦ density (K j)) atTop (𝓝 (pivot t)) := by
    simpa only [prob_eq] using hx
  have hk := sharp_graph_volume h ht f hn hd b hb
  filter_upwards [hk,hx.eventually_const_lt (pivot_pos t)] with j hj hpos
  have hh := (div_le_iff₀ (graphModel_pos t H (f j).graph)).mp hj
  refine (volume_anti (hK j).1).trans (hh.trans ?_)
  change b * modelB t H (N j) (density (K j)) ≤ b * modelB t H (N j) (cap (pivot t) (N j))
  rw [← prob_eq]
  have hy' := (hK j).2.1
  exact mul_le_mul_of_nonneg_left (modelB_mono h t (N j) ⟨hpos,hy'.trans (hc j)⟩
    ⟨hpos.trans_le hy',hc j⟩ hy') (zero_lt_one.trans hb).le

theorem sharp_envelope (h : Scalar.Profile H) (ht : 1 ≤ t) (he : 0 < ε) :
    ∀ᶠ n in atTop, Envelope n (cap (pivot t) n) ((1+ε)*leading t n) := by
  by_contra hbad
  have hex : ∀ j : ℕ, ∃ X : GraphPoint, j < X.n ∧
      prob X.graph ≤ cap (pivot t) X.n ∧ (1+ε)*leading t X.n < X.vol := by
    intro j
    by_contra! hno
    apply hbad
    filter_upwards [eventually_gt_atTop j] with n hn
    intro V fin dec inh G hcard hg
    subst n
    exact hno ⟨V,fin,dec,inh,G,inferInstance⟩ hn hg
  choose X hX using hex
  have hn : Tendsto (fun j ↦ (X j).n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact hj.trans (hX j).1.le
  let a := 1+ε/2
  have ha : 1 < a := by unfold a; linarith
  have ha' := zero_lt_one.trans ha
  have hh := sharp_along h ht X hn (fun j ↦ (hX j).2.1) ha
  have hb : 1 < (1+ε)/a := (one_lt_div ha').mpr (by unfold a; linarith)
  have hr := ((shifted_ratio h ht).comp hn).eventually_lt_const hb
  obtain ⟨j,hj,hjr⟩ := (hh.and hr).exists
  have hl := leading_pos t (Fintype.card_pos (α := (X j).V))
  have hm := (div_lt_iff₀ hl).mp hjr
  have hc := mul_lt_mul_of_pos_left hm ha'
  rw [← mul_assoc,mul_div_cancel₀ _ ha'.ne'] at hc
  exact (hX j).2.2.not_ge (hj.trans hc.le)

def plusRatio (t n : ℕ) := ((fPlus n (1-pivot t):ℝ)/n.factorial) / leading t n
def minusRatio (t n : ℕ) := (fMinus n (pivot t):ℝ) * leading t n

theorem sharp_sides (h : Scalar.Profile H) (ht : 1 ≤ t) (he : 0 < ε) :
    ∀ᶠ n in atTop, plusRatio t n ≤ 1+ε ∧ 1-ε ≤ minusRatio t n := by
  have hp := pivot_pos t
  have hp' := pivot_lt_one ht
  filter_upwards [eventually_gt_atTop (0 : ℕ),sharp_envelope h ht he,
    attain h (sub_pos.mpr hp') (sub_lt_self _ hp) zero_lt_one,
    attain h hp hp' zero_lt_one] with n hn henv ha hb
  obtain ⟨c,e,hR,hc,_⟩ := ha.1
  obtain ⟨d,f,hS,hd,_⟩ := hb.2
  obtain ⟨hp₁,hm₁⟩ := envelope_extrema hn henv ⟨c,e,hR,hc⟩ ⟨d,f,hS,hd⟩
  refine ⟨(div_le_iff₀ (leading_pos t hn)).mpr hp₁,?_⟩
  have hpos : 0 < 1+ε := by positivity
  calc
    1-ε ≤ 1/(1+ε) := by rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg ε]
    _ ≤ minusRatio t n := by
      rw [minusRatio,div_le_iff₀ hpos]
      linarith only [hm₁]

#print axioms sharp_envelope
#print axioms sharp_sides
end
end KiwiLean.P6b.Reciprocal

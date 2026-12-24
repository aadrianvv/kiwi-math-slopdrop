import KiwiLean.P6b.NearCapInteger
import KiwiLean.P6b.IrrationalPhase

/-! P6b §4: a half phase gives a strict uniform envelope, not merely
failure of equality for each particular graph. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a Deletion Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p : ℝ} {N : ℕ → ℕ}

theorem phase_half_envelope
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hN : Tendsto N atTop atTop)
    (hf : Tendsto (fun j ↦ Int.fract ((N j : ℝ)*smallMass t (cap p (N j))))
      atTop (𝓝 (1/2))) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ j in atTop,
      Envelope (N j) (cap p (N j)) (c * movingB t H p (N j)) := by
  classical
  by_contra hno
  let c (i : ℕ) := 1-(1 : ℝ)/((i : ℝ)+1)/2
  have hc (i : ℕ) : 0 < c i ∧ c i < 1 := by
    have hh : (1 : ℝ)/((i : ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    unfold c
    exact ⟨by linarith only [hh],sub_lt_self _ (by positivity)⟩
  have hct : Tendsto c atTop (𝓝 1) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2).const_sub (1 : ℝ)
    rw [zero_div,sub_zero] at hh
    exact hh
  have hbad (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ ∃ g : GraphPoint,
      g.n = N j ∧ prob g.graph ≤ cap p g.n ∧ c i * movingB t H p g.n < g.vol := by
    by_contra! hall
    apply hno
    refine ⟨c i,(hc i).1,(hc i).2,?_⟩
    filter_upwards [eventually_ge_atTop i] with j hj
    intro V fin dec inh G hcard hprob
    let g : GraphPoint := ⟨V,fin,dec,inh,G,inferInstance⟩
    have he : g.n = N j := hcard
    have hh : prob g.graph ≤ cap p g.n := by rw [he]; exact hprob
    have hout := hall j hj g he hh
    rw [he] at hout
    exact hout
  choose φ hφ using hbad
  choose g hg using fun i ↦ (hφ i).2
  have hφ' : Tendsto φ atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [eventually_ge_atTop M] with i hi
    exact hi.trans (hφ i).1
  have hn : Tendsto (fun j ↦ (g j).n) atTop atTop :=
    (hN.comp hφ').congr' (Eventually.of_forall (fun j ↦ (hg j).1.symm))
  have hs : ∀ a : ℝ, a < 1 → ∀ᶠ j in atTop,
      a < (g j).vol/movingB t H p (g j).n := by
    intro a ha
    filter_upwards [hct.eventually_const_lt ha,hn.eventually (movingB_pos H ht hl hu)] with j hj hk
    exact hj.trans ((lt_div_iff₀ hk).mpr (hg j).2.2)
  obtain ⟨m,hm,hlim⟩ := integer_of_cap_lower h ht hl hu
    (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph) hn (fun j ↦ (hg j).2.1) hs
  have hphase : Tendsto (fun j ↦ Int.fract (((g j).n : ℝ)*smallMass t (cap p (g j).n)))
      atTop (𝓝 (1/2)) := by
    refine (hf.comp hφ').congr' ?_
    filter_upwards with j
    simp only [Function.comp_apply,(hg j).1]
  have hgap := integer_gap_of_phase_half
    (x := fun j ↦ ((g j).n : ℝ)*smallMass t (cap p (g j).n)) hphase
  obtain ⟨j,hj,hk,hm'⟩ := (hgap.and (hm.and
    (hlim.eventually_lt_const (show (0 : ℝ) < 1/4 by norm_num)))).exists
  exact hm'.not_ge (hj (m j) hk)

#print axioms phase_half_envelope
end
end KiwiLean.P6b.Extremes
